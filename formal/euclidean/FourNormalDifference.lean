import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Second squared-radius differences of the four-dimensional normal fibers.
The closed superlevel is kept even if it has positive mass at height zero. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace FourNormalDifference

def squarePositive (u : ℝ) : ℝ := (max u 0)^2

def second (h u : ℝ) : ℝ :=
  (squarePositive (u+2*h) - 2*squarePositive (u+h) + squarePositive u) / h^2

theorem right_value {h u : ℝ} (hh : 0 < h) (hu : 0 ≤ u) : second h u = 2 := by
  unfold second squarePositive
  rw [max_eq_left (by linarith : 0 ≤ u+2*h), max_eq_left (by linarith : 0 ≤ u+h), max_eq_left hu]
  apply (div_eq_iff (pow_ne_zero 2 hh.ne')).mpr
  ring

theorem outside {h u : ℝ} (hh : 0 ≤ h) (hu : u+2*h ≤ 0) : second h u = 0 := by
  simp [second,squarePositive,max_eq_right hu,max_eq_right (by linarith : u+h ≤ 0),
    max_eq_right (by linarith : u ≤ 0)]

theorem bounds {h u : ℝ} (hh : 0 < h) : 0 ≤ second h u ∧ second h u ≤ 2 := by
  by_cases hu : 0 ≤ u
  · simp [right_value hh hu]
  by_cases hleft : u+2*h ≤ 0
  · simp [outside hh.le hleft]
  have hp : 0 ≤ u+2*h := (le_of_not_ge hleft)
  unfold second squarePositive
  rw [max_eq_left hp, max_eq_right (le_of_not_ge hu)]
  have hh2 := sq_pos_of_pos hh
  constructor <;> first | apply div_nonneg _ hh2.le | apply (div_le_iff₀ hh2).mpr
  all_goals
    by_cases hm : 0 ≤ u+h
    · rw [max_eq_left hm]
      nlinarith [sq_nonneg u, mul_nonneg hm (show 0 ≤ h-u by linarith)]
    · rw [max_eq_right (le_of_not_ge hm)]
      nlinarith [sq_nonneg (u+2*h), mul_nonneg (show 0 ≤ h-(u+2*h) by linarith)
        (show 0 ≤ h+(u+2*h) by linarith)]

theorem pointwise (u : ℝ) : Tendsto (fun h => second h u) (𝓝[>] 0)
    (𝓝 (if 0 ≤ u then (2:ℝ) else 0)) := by
  by_cases hu : 0 ≤ u
  · rw [if_pos hu]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh using (right_value hh hu).symm
  · rw [if_neg hu]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by linarith : 0 < -u/2))] with h hh hl
    exact (outside (le_of_lt (show 0 < h from hh)) (by change h < -u/2 at hl; linarith)).symm

theorem integral_limit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (m : X → ℝ) (hm : Measurable m) (hfinite : μ {x | -2 ≤ m x} < ⊤) :
    Tendsto (fun h => ∫ x, second h (m x) ∂μ) (𝓝[>] 0)
      (𝓝 (2 * μ.real {x | 0 ≤ m x})) := by
  classical
  let T := {x : X | -2 ≤ m x}
  let S := {x : X | 0 ≤ m x}
  have hT : MeasurableSet T := measurableSet_le measurable_const hm
  have hS : MeasurableSet S := measurableSet_le measurable_const hm
  have hb : Integrable (T.indicator (fun _ : X => (2:ℝ))) μ :=
    (integrable_indicator_iff hT).mpr (integrableOn_const.mpr (.inr hfinite))
  have hlim : Tendsto (fun h => ∫ x, second h (m x) ∂μ) (𝓝[>] 0)
        (𝓝 (∫ x, S.indicator (fun _ : X => (2:ℝ)) x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (T.indicator (fun _ : X => (2:ℝ)))
    · exact Eventually.of_forall (fun h =>
        (show Measurable (fun x => second h (m x)) by unfold second squarePositive; fun_prop).aestronglyMeasurable)
    · have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1 :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
      filter_upwards [self_mem_nhdsWithin,hsmall] with h hh hsmall
      change 0 < h at hh
      apply ae_of_all
      intro x
      by_cases hmem : x ∈ T
      · rw [indicator_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg (bounds (u:=m x) hh).1]
        exact (bounds hh).2
      · have hm' : ¬ -2 ≤ m x := hmem
        rw [outside hh.le (by linarith : m x+2*h ≤ 0), norm_zero, indicator_of_not_mem hmem]
    · exact hb
    · exact ae_of_all μ fun x => by simpa [S, Set.indicator_apply] using pointwise (m x)
  simpa [integral_indicator hS, Measure.real, mul_comm, S] using hlim

#print axioms pointwise
#print axioms integral_limit
end FourNormalDifference
