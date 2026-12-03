import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace CurvedKP

private theorem transition_monotone : Monotone Real.smoothTransition := by
  have inc : Monotone expNegInvGlue := by
    intro x y hxy
    by_cases hx : x ≤ 0
    · rw [expNegInvGlue.zero_of_nonpos hx]
      exact expNegInvGlue.nonneg _
    · have x0 := lt_of_not_ge hx
      have y0 := lt_of_lt_of_le x0 hxy
      simp only [expNegInvGlue,if_neg hx,if_neg (not_le.mpr y0),Real.exp_le_exp,neg_le_neg_iff]
      exact inv_anti₀ x0 hxy
  intro x y hxy
  unfold Real.smoothTransition
  apply (div_le_div_iff₀ (Real.smoothTransition.pos_denom x) (Real.smoothTransition.pos_denom y)).2
  have e := mul_le_mul (inc hxy) (inc (by linarith : 1-y ≤ 1-x)) (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
  nlinarith only [e]

def capStep (a w x : ℝ) := Real.smoothTransition ((x-a+w)/w)

private theorem capStep_smooth (a w : ℝ) : ContDiff ℝ 2 (capStep a w) :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.sub contDiff_const).add contDiff_const).div_const _)

private theorem capStep_mono (a : ℝ) {w : ℝ} (hw : 0<w) : Monotone (capStep a w) :=
  fun _ _ h => transition_monotone (div_le_div_of_nonneg_right (by linarith) hw.le)

theorem capStep_range (a w x : ℝ) : capStep a w x ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem capStep_endpoints (a : ℝ) {w : ℝ} (hw : 0<w) (x : ℝ) :
    (a ≤ x → capStep a w x=1) ∧ (x ≤ a-w → capStep a w x=0) := by
  constructor
  · intro hx
    apply Real.smoothTransition.one_of_one_le
    exact (one_le_div hw).2 (by linarith)
  · intro hx
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)

/-- A concrete C², one-sided cap smoothing and its probability law. Its
derivative is nonnegative everywhere, including the transition endpoints. -/
theorem capStep_law (a : ℝ) {w : ℝ} (hw : 0<w) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (∀ s, capStep a w s=ν.real (Iic s)) ∧
      (∀ s, 0≤deriv (capStep a w) s) ∧
      (∀ s, HasDerivAt (capStep a w) (deriv (capStep a w) s) s) ∧
      (∀ s, HasDerivAt (deriv (capStep a w)) (deriv (deriv (capStep a w)) s) s) := by
  let H := capStep a w
  have hc : ContDiff ℝ 2 H := capStep_smooth a w
  have dh (s : ℝ) : HasDerivAt H (deriv H s) s := ((hc.differentiable (by norm_num)) s).hasDerivAt
  let S : StieltjesFunction := ⟨H,capStep_mono a hw,fun _ => hc.continuous.continuousAt.continuousWithinAt⟩
  have lo : Tendsto S atBot (𝓝 0) := by
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_le_atBot (a-w)] with x hx
    exact ((capStep_endpoints a hw x).2 hx).symm
  have hi : Tendsto S atTop (𝓝 1) := by
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop a] with x hx
    exact ((capStep_endpoints a hw x).1 hx).symm
  refine ⟨S.measure,⟨by simp [S.measure_univ lo hi]⟩,?_,?_,dh,?_⟩
  · intro x
    change H x = (S.measure (Iic x)).toReal
    rw [S.measure_Iic lo,sub_zero,ENNReal.toReal_ofReal (capStep_range _ _ _).1]
  · intro x
    apply ge_of_tendsto (dh x).tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg (inv_nonneg.mpr (show 0<t from ht).le)
      (sub_nonneg.mpr (capStep_mono a hw (by linarith [show 0<t from ht] : x≤x+t)))
  · intro x
    have hd : ContDiff ℝ 1 (deriv H) := (contDiff_succ_iff_deriv.mp hc).2.2
    exact ((hd.differentiable le_rfl) x).hasDerivAt

#print axioms capStep_range
#print axioms capStep_endpoints
#print axioms capStep_law
end CurvedKP
