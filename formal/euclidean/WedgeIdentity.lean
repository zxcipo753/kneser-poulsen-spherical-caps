import WedgeExcess
import WedgeLayer

/-! Positive angular mixture formula for the Lebesgue volumes of tilted and opposite wedges. -/
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal
namespace WedgeIdentity
open WedgeExcess WedgeLayer WedgeMixture

theorem cutoff_measurable (a b : ℝ) : Measurable (cutoff a b) := by unfold cutoff; fun_prop
theorem cutoff_nonneg (a b β : ℝ) : 0 ≤ cutoff a b β := by
  apply div_nonneg _ (sq_nonneg _)
  nlinarith [sq_nonneg (a-b*cos β),sq_nonneg (b*sin β), congrArg (· * b^2) (sin_sq_add_cos_sq β)]

theorem window_finite (a b α r : ℝ) : volume (window a b α r) ≠ ⊤ :=
  ((measure_mono inter_subset_right).trans_lt (by simp : volume (Ioo (-π) π) < ⊤)).ne

theorem gain_finite (a b α r : ℝ) : volume (gain a b α r) ≠ ⊤ :=
  ((measure_mono (fun _ h => h.1 : gain a b α r ⊆ Ioo α π)).trans_lt (by simp)).ne

theorem window_eq_add (a b α r : ℝ) (hr : 0 < r) (hα : α ∈ Icc 0 π) :
    volume (window a b α r) = volume (window a b π r) + volume (gain a b α r) := by
  have h := WedgeExcess.all_cuts (a:=a) (b:=b) hr hα
  have hh : volume.real (window a b α r) = volume.real (window a b π r) + volume.real (gain a b α r) := by linarith
  have he := congrArg ENNReal.ofReal hh
  rw [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg] at he
  simpa only [measureReal_def, ENNReal.ofReal_toReal (window_finite a b α r),
    ENNReal.ofReal_toReal (window_finite a b π r), ENNReal.ofReal_toReal (gain_finite a b α r)] using he

theorem measurable_window (a b α : ℝ) : Measurable (fun r => volume (window a b α r)) := by
  let A : Set (ℝ × ℝ) := {p | p.2 ∈ Ioo (-π) π ∧ a ≤ p.1*cos p.2 ∧ b ≤ p.1*cos (p.2-α)}
  have hA : MeasurableSet A := (measurableSet_Ioo.preimage measurable_snd).inter
    ((isClosed_le continuous_const (continuous_fst.mul (continuous_cos.comp continuous_snd))).measurableSet.inter
      (isClosed_le continuous_const (continuous_fst.mul (continuous_cos.comp
        (continuous_snd.sub continuous_const)))).measurableSet)
  convert measurable_measure_prodMk_left (ν:=(volume : Measure ℝ)) hA using 1
  ext r : 1
  congr 1; ext θ; change ((_ ∧ _) ∧ _) ↔ _ ∧ _ ∧ _; tauto

theorem measurable_weight (s : ℝ) : Measurable (weight s) := by unfold weight; fun_prop

theorem integral_gain (a b α s : ℝ) :
    (∫⁻ r in Ioi 0, weight s r * volume (gain a b α r)) =
    ∫⁻ β in Ioo α π, ENNReal.ofReal ((2/3:ℝ)*profile (3/2) s (cutoff a b β)) := by
  classical
  let k (r β : ℝ) := if cutoff a b β < r^2 then weight s r else 0
  have hk : Measurable (Function.uncurry k) := by
    change Measurable (fun p : ℝ × ℝ => if cutoff a b p.2 < p.1^2 then weight s p.1 else 0)
    exact Measurable.ite (measurableSet_lt ((cutoff_measurable ..).comp measurable_snd) (by fun_prop))
      ((measurable_weight s).comp measurable_fst) measurable_const
  have row (r : ℝ) : weight s r * volume (gain a b α r) = ∫⁻ β in Ioo α π, k r β := by
    let S := {β : ℝ | cutoff a b β < r^2}
    have hm : MeasurableSet S := measurableSet_lt (cutoff_measurable a b) measurable_const
    have hgain : gain a b α r = S ∩ Ioo α π := by ext β; exact and_comm
    change _ = ∫⁻ β in Ioo α π, S.indicator (fun _ => weight s r) β
    rw [lintegral_indicator_const hm, Measure.restrict_apply hm,hgain]
  simp_rw [row]
  rw [lintegral_lintegral_swap hk.aemeasurable]
  exact lintegral_congr (fun β => layer s (cutoff a b β) (cutoff_nonneg ..))

theorem volume_identity (a b α s : ℝ) (hα : α ∈ Icc 0 π) :
    volume (WedgePolar.wedge a b α s) = volume (WedgePolar.wedge a b π s) +
    ∫⁻ β in Ioo α π, ENNReal.ofReal ((2/3:ℝ)*profile (3/2) s (cutoff a b β)) := by
  rw [WedgePolar.cylindrical,WedgePolar.cylindrical,← integral_gain]
  change (∫⁻ r in Ioi 0, weight s r * volume (window a b α r)) = (∫⁻ r in Ioi 0, weight s r * volume (window a b π r)) + (∫⁻ r in Ioi 0, weight s r * volume (gain a b α r))
  rw [← lintegral_add_left ((measurable_weight s).mul (measurable_window a b π))]
  apply setLIntegral_congr_fun measurableSet_Ioi; apply ae_of_all; intro r hr
  rw [window_eq_add _ _ _ _ hr hα,mul_add]

theorem wedge_finite (a b α s : ℝ) : volume (WedgePolar.wedge a b α s) ≠ ⊤ := by
  let R := sqrt (max s 0)
  let I := Icc (-R) R
  have h (x : ℝ) (hx : x^2 ≤ s) : x ∈ I := by
    apply abs_le.mp
    have h2 := sq_sqrt (le_max_right s 0)
    exact (sq_le_sq₀ (abs_nonneg x) (sqrt_nonneg _)).mp
      (by rw [sq_abs]; exact (hx.trans (le_max_left ..)).trans_eq h2.symm)
  have hsub : WedgePolar.wedge a b α s ⊆ (I ×ˢ I) ×ˢ I := by
    intro p hp
    have hh := hp.2
    exact ⟨⟨h _ (by nlinarith [sq_nonneg p.1.2,sq_nonneg p.2]), h _ (by nlinarith [sq_nonneg p.1.1,sq_nonneg p.2])⟩,
      h _ (by nlinarith [sq_nonneg p.1.1,sq_nonneg p.1.2])⟩
  apply ((measure_mono hsub).trans_lt _).ne
  rw [Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod,Measure.prod_prod]
  dsimp [I]; rw [volume_Icc]; finiteness

theorem real_identity (a b α s : ℝ) (hα : α ∈ Icc 0 π) :
    volume.real (WedgePolar.wedge a b α s) = volume.real (WedgePolar.wedge a b π s) +
    (2/3:ℝ) * ∫ β in Ioo α π, profile (3/2) s (cutoff a b β) := by
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo α π)) :=
    ⟨by rw [Measure.restrict_apply_univ]; simp⟩
  have hi := integrable_profile ((volume : Measure ℝ).restrict (Ioo α π)) (cutoff a b)
    (cutoff_measurable ..) (cutoff_nonneg a b) (3/2) (by norm_num) s
  have hn (β : ℝ) : 0 ≤ (2/3:ℝ)*profile (3/2) s (cutoff a b β) :=
    mul_nonneg (by norm_num) (rpow_nonneg (le_max_right _ _) _)
  rw [measureReal_def,volume_identity _ _ _ _ hα,
    ← ofReal_integral_eq_lintegral_ofReal (hi.const_mul (2/3:ℝ)) (ae_of_all _ hn), ENNReal.toReal_add (wedge_finite a b π s) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (integral_nonneg hn),integral_const_mul]
  rfl

#print axioms real_identity
end WedgeIdentity
