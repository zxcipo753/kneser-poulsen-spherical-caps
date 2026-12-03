import ShellIntegration
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open Set Metric MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace CurvedKP

private theorem compact_time_integral {m : ℕ} (F D : ℝ → Ambient m → ℝ)
    (cF : Continuous (Function.uncurry F)) (cD : Continuous (Function.uncurry D))
    (dF : ∀ t x, HasDerivAt (fun s => F s x) (D t x) t)
    (K : Set (Ambient m)) (hK : IsCompact K)
    (outside : ∀ t x, x ∉ K → F t x = 0 ∧ D t x = 0) (a : ℝ) :
    HasDerivAt (fun t => ∫ x, F t x) (∫ x, D a x) a := by
  have cFt (t : ℝ) : Continuous (F t) := cF.comp (continuous_const.prodMk continuous_id)
  have cDt (t : ℝ) : Continuous (D t) := cD.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall a 1).prod hK).bddAbove_image cD.norm.continuousOn
  have bound : Integrable (K.indicator (fun _ => C)) (volume : Measure (Ambient m)) :=
    (integrableOn_const.mpr (Or.inr hK.measure_lt_top)).integrable_indicator hK.measurableSet
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume) (bound:=K.indicator (fun _ => C))
    (ε:=1) zero_lt_one (Eventually.of_forall (fun t => (cFt t).aestronglyMeasurable))
    ((cFt a).integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun x hx => (outside a x hx).1))
    (cDt a).aestronglyMeasurable _ bound (ae_of_all _ (fun x t _ => dF t x))).2
  apply ae_of_all
  intro x t ht
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact hC ⟨(t,x),⟨ball_subset_closedBall ht,hx⟩,rfl⟩
  · simp [Set.indicator,hx,(outside t x hx).2]

/-- Differentiate the smoothed intersection of actually moving affine cuts
under an ambient radial test. No first-variation identity is assumed. -/
theorem moving_cap_derivative {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p v : ι → ℝ → Ambient m) (dp : ∀ i t, HasDerivAt (p i) (v i t) t)
    (cv : ∀ i, Continuous (v i)) (a : ι → ℝ) (h h₁ : ι → ℝ → ℝ)
    (dh : ∀ i t, HasDerivAt (h i) (h₁ i t) t) (ch₁ : ∀ i, Continuous (h₁ i))
    (g : ℝ → ℝ) (cg : Continuous g) (R : ℝ) (hR : 0 ≤ R)
    (cut : ∀ s, R^2<s → g s=0) (t : ℝ) :
    HasDerivAt (fun t => ∫ x : Ambient m, g (‖x‖^2) * ∏ i, h i (inner (p i t) x-a i))
      (∫ x : Ambient m, g (‖x‖^2) * ∑ i, (∏ j ∈ Finset.univ.erase i, h j (inner (p j t) x-a j)) *
        (h₁ i (inner (p i t) x-a i) * inner (v i t) x)) t := by
  have cp (i : ι) : Continuous (p i) := continuous_iff_continuousAt.mpr fun t => (dp i t).continuousAt
  have ch (i : ι) : Continuous (h i) := continuous_iff_continuousAt.mpr fun t => (dh i t).continuousAt
  apply compact_time_integral _ _ _ _ _ (closedBall (0 : Ambient m) R) (isCompact_closedBall _ _) _ t
  · unfold Function.uncurry
    fun_prop (disch := assumption)
  · unfold Function.uncurry
    fun_prop (disch := assumption)
  · intro t x
    have di (i : ι) : HasDerivAt (fun s => inner (p i s) x-a i) (inner (v i t) x) t := by
      simpa using ((HasDerivAt.inner ℝ (dp i t) (hasDerivAt_const t x)).sub_const (a i))
    have dprod := HasDerivAt.finset_prod (u:=Finset.univ) (f:=fun i s => h i (inner (p i s) x-a i))
      (fun i _ => (dh i _).comp t (di i))
    exact dprod.const_mul _
  · intro t x hx
    have hr : R < ‖x‖ := by simpa [mem_closedBall,not_le] using hx
    simp [cut _ ((sq_lt_sq₀ hR (norm_nonneg x)).2 hr)]

/-- Each differentiated cap contributes its ordered pair fluxes. The radial
test g is the first derivative of the shell test used in the endpoint proof. -/
theorem moving_cap_flux {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (p : ι → Ambient m) (v : Ambient m) (tangent : inner (p i) v = (0:ℝ))
    (a : ι → ℝ) (h h₁ h₂ : ι → ℝ → ℝ) (dh : ∀ j t, HasDerivAt (h j) (h₁ j t) t)
    (dh₁ : ∀ j t, HasDerivAt (h₁ j) (h₂ j t) t)
    (g g₁ : ℝ → ℝ) (dg : ∀ s, HasDerivAt g (g₁ s) s) (cg₁ : Continuous g₁)
    (R : ℝ) (hR : 0 ≤ R) (cut : ∀ s, R^2<s → g s=0 ∧ g₁ s=0) :
    (∫ x : Ambient m, g₁ (‖x‖^2)*(2*inner x v) *
      (h₁ i (inner (p i) x-a i) * ∏ j ∈ Finset.univ.erase i, h j (inner (p j) x-a j))) =
    -(∫ x : Ambient m, g (‖x‖^2) *
      (h₁ i (inner (p i) x-a i) * ∑ j ∈ Finset.univ.erase i,
        (∏ l ∈ (Finset.univ.erase i).erase j, h l (inner (p l) x-a l)) *
        (h₁ j (inner (p j) x-a j)*inner (p j) v))) := by
  have ch (j : ι) : Continuous (h j) := continuous_iff_continuousAt.mpr fun t => (dh j t).continuousAt
  have ch₁ (j : ι) : Continuous (h₁ j) := continuous_iff_continuousAt.mpr fun t => (dh₁ j t).continuousAt
  apply spherical_shell_by_parts v g g₁ dg cg₁ R hR cut
  · fun_prop (disch := assumption)
  · fun_prop (disch := assumption)
  · exact tangent_cut_product (Finset.univ.erase i) (p i) v p tangent (a i) a
      (h₁ i) (h₂ i) (dh₁ i) h h₁ dh

#print axioms moving_cap_derivative
#print axioms moving_cap_flux
end CurvedKP
