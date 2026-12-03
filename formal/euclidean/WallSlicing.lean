import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Integrating real clipped-ball section volumes and eliminating a normal by a
Lebesgue-measure-preserving rotation and a one-dimensional slice. -/
noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace ENNReal
namespace WallSlicing

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- Jensen's inequality for each section of a finite-volume measurable family
passes to its product measure. No independent integrability hypothesis is needed. -/
theorem convex_volume_of_sections {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (A : ℝ → Set (X × Y)) (hm : ∀ s, MeasurableSet (A s))
    (hf : ∀ s, (μ.prod ν) (A s) ≠ ⊤)
    (hc : ∀ x : X, ConvexOn ℝ univ (fun s => ν.real (Prod.mk x ⁻¹' A s))) :
    ConvexOn ℝ univ (fun s => (μ.prod ν).real (A s)) := by
  let f := fun (s : ℝ) (x : X) => ν (Prod.mk x ⁻¹' A s)
  have hme s : Measurable (f s) := measurable_measure_prodMk_left (hm s)
  have hfinite s : (∫⁻ x, f s x ∂μ) ≠ ⊤ := by
    simpa only [Measure.prod_apply (hm s), f] using hf s
  have hi s := integrable_toReal_of_lintegral_ne_top (hme s).aemeasurable (hfinite s)
  have he s : (μ.prod ν).real (A s) = ∫ x, (f s x).toReal ∂μ := by
    rw [integral_toReal (hme s).aemeasurable (Measure.ae_measure_lt_top (hm s) (hf s)),
      measureReal_def, Measure.prod_apply (hm s)]
  refine ⟨convex_univ, ?_⟩
  intro s hs t ht a b ha hb hab
  simp only [he, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi s).const_mul a) ((hi t).const_mul b)]
  exact integral_mono (hi _) (((hi _).const_mul _).add ((hi _).const_mul _))
    (fun x => (hc x).2 hs ht ha hb hab)

def region {m k : ℕ} (n : Fin k → E m) (b : Fin k → ℝ) (s : ℝ) : Set (E m) :=
  {x | ‖x‖^2 ≤ s ∧ ∀ i, b i ≤ inner (n i) x}

theorem region_measurable {m k} (n : Fin k → E m) (b : Fin k → ℝ) (s : ℝ) :
    MeasurableSet (region n b s) := by
  have h : region n b s = {x : E m | ‖x‖^2 ≤ s} ∩ ⋂ i, {x | b i ≤ inner (n i) x} := by
    ext x
    simp [region]
  rw [h]
  apply MeasurableSet.inter (isClosed_le (continuous_norm.pow 2) continuous_const).measurableSet
  exact MeasurableSet.iInter (fun i => (isClosed_le continuous_const
    (continuous_const.inner continuous_id)).measurableSet)

theorem region_finite {m k} (n : Fin k → E m) (b : Fin k → ℝ) (s : ℝ) :
    volume (region n b s) ≠ ⊤ := by
  refine ((measure_mono (t := closedBall (0 : E m) (|s| + 1)) ?_).trans_lt
    (isCompact_closedBall _ _).measure_lt_top).ne
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  have h := hx.1
  nlinarith [sq_nonneg (‖x‖ - 1/2), le_abs_self s]

def tail {m} (x : E (m+1)) : E m := (WithLp.equiv 2 _).symm (fun i => x i.succ)

def split (m : ℕ) : E (m+1) ≃ᵐ ℝ × E m :=
  ((EuclideanSpace.measurableEquiv (Fin (m+1))).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (EuclideanSpace.measurableEquiv (Fin m)).symm)

theorem split_preserving (m : ℕ) : MeasurePreserving (split m) := by
  exact ((MeasurePreserving.id (μ := (volume : Measure ℝ))).prod
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin m)).symm).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).comp
      (EuclideanSpace.volume_preserving_measurableEquiv (Fin (m+1))))

theorem split_apply {m} (x : E (m+1)) : split m x = (x 0, tail x) := rfl

theorem inner_head_tail {m} (x y : E (m+1)) :
    (inner x y : ℝ) = x 0 * y 0 + inner (tail x) (tail y) := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, PiLp.inner_apply]
  simp [tail, mul_comm]

theorem norm_sq_head_tail {m} (x : E (m+1)) :
    ‖x‖^2 = (x 0)^2 + ‖tail x‖^2 := by
  simpa only [real_inner_self_eq_norm_sq, pow_two] using inner_head_tail x x


theorem align_first {m} (v : E (m+1)) :
    ∃ R : E (m+1) ≃ₗᵢ[ℝ] E (m+1), R v = EuclideanSpace.single 0 ‖v‖ := by
  let w : E (m+1) := EuclideanSpace.single 0 ‖v‖
  exact ⟨(ℝ ∙ (v-w))ᗮ.reflection, Submodule.reflection_sub (by simp [w])⟩

def WallConvex (m k : ℕ) : Prop :=
  ∀ (n : Fin k → E m) (b : Fin k → ℝ),
    ConvexOn ℝ univ (fun s => volume.real (region n b s))

theorem convex_shift {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (c : ℝ) :
    ConvexOn ℝ univ (fun s => f (s-c)) := by
  simpa [Function.comp_def, sub_eq_add_neg] using hf.translate_left (-c)

/-- Each additional normal costs one dimension. The reflection works for the
zero normal as well, so constant, coincident and redundant cuts are included. -/
theorem eliminate_one {m k : ℕ} (h : WallConvex m k) : WallConvex (m+1) (k+1) := by
  intro n b
  obtain ⟨R, hR⟩ := align_first (n 0)
  let g := fun v : ℝ × E m => R.symm ((split m).symm v)
  have hg : MeasurePreserving g := R.symm.measurePreserving.comp (split_preserving m).symm
  let A := fun s => g ⁻¹' region n b s
  have hm s : MeasurableSet (A s) := (region_measurable n b s).preimage hg.measurable
  have he s : (volume.prod volume) (A s) = volume (region n b s) :=
    hg.measure_preimage (region_measurable n b s).nullMeasurableSet
  suffices hc : ConvexOn ℝ univ (fun s => (volume.prod volume).real (A s)) by
    simpa only [measureReal_def, he] using hc
  apply convex_volume_of_sections _ _ A hm (fun s => (he s) ▸ region_finite n b s)
  intro y
  let n' := fun i : Fin k => tail (R (n i.succ))
  let b' := fun i : Fin k => b i.succ - R (n i.succ) 0 * y
  have mem_fiber (s : ℝ) (z : E m) :
      z ∈ Prod.mk y ⁻¹' A s ↔ b 0 ≤ ‖n 0‖*y ∧ z ∈ region n' b' (s-y^2) := by
    let w := (split m).symm (y,z)
    have hp : (w 0, tail w) = (y,z) := by rw [← split_apply]; exact (split m).apply_symm_apply _
    have hy : w 0 = y := congrArg Prod.fst hp
    have hz : tail w = z := congrArg Prod.snd hp
    have hdot i : (inner (n i) (R.symm w) : ℝ) = inner (R (n i)) w := by
      simpa only [R.apply_symm_apply] using (R.inner_map_map (n i) (R.symm w)).symm
    have h0 : (inner (n 0) (R.symm w) : ℝ) = ‖n 0‖*y := by
      rw [hdot, hR, EuclideanSpace.inner_single_left, hy]
      rfl
    have hi i : (inner (n i.succ) (R.symm w) : ℝ) =
        R (n i.succ) 0 * y + inner (n' i) z := by
      rw [hdot, inner_head_tail, hy, hz]
    change (‖R.symm w‖ ^ 2 ≤ s ∧ ∀ i, b i ≤ inner (n i) (R.symm w)) ↔
      b 0 ≤ ‖n 0‖*y ∧ ‖z‖^2 ≤ s-y^2 ∧ ∀ i, b' i ≤ inner (n' i) z
    rw [R.symm.norm_map, norm_sq_head_tail, hy, hz, Fin.forall_fin_succ, h0]
    simp only [hi, b', sub_le_iff_le_add, le_sub_iff_add_le, add_comm]
    tauto
  by_cases hy : b 0 ≤ ‖n 0‖*y
  · have heq s : Prod.mk y ⁻¹' A s = region n' b' (s-y^2) :=
      Set.ext (fun z => (mem_fiber s z).trans (and_iff_right hy))
    simpa only [heq] using (convex_shift (h n' b') (y^2))
  · have heq s : Prod.mk y ⁻¹' A s = ∅ := by
      ext z
      simp [mem_fiber s z, hy]
    simpa only [heq, measureReal_empty] using
      (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (univ : Set ℝ)))

theorem reduce_to_three (base : WallConvex 3 2) (k : ℕ) : WallConvex (3+k) (2+k) := by
  induction k with
  | zero => exact base
  | succ k ih => exact eliminate_one ih

end WallSlicing
