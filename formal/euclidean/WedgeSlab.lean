import WedgeMixture
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual three-dimensional product Lebesgue volume of a ball cut by a slab. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace WedgeSlab

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def slab (a b s : ℝ) : Set (ℝ × Plane) :=
  {p | p.1 ∈ Icc a b ∧ p.1^2 + ‖p.2‖^2 ≤ s}

theorem disk_volume (t : ℝ) :
    volume {v : Plane | ‖v‖^2 ≤ t} = ENNReal.ofReal (max t 0) * ENNReal.ofReal Real.pi := by
  by_cases ht : 0 ≤ t
  · have eqball : {v : Plane | ‖v‖^2 ≤ t} = closedBall 0 (Real.sqrt t) := by
      ext v
      simp only [mem_setOf_eq, mem_closedBall, dist_zero_right]
      rw [← sq_le_sq₀ (norm_nonneg v) (Real.sqrt_nonneg _), Real.sq_sqrt ht]
    rw [eqball, InnerProductSpace.volume_closedBall_of_dim_even (k:=1) (by simp [Plane])]
    simp [Plane, Nat.factorial, ← ENNReal.ofReal_pow (Real.sqrt_nonneg t), Real.sq_sqrt ht,
      max_eq_left ht]
  · have he : {v : Plane | ‖v‖^2 ≤ t} = ∅ :=
      Set.Subset.antisymm (fun v hv => (ht ((sq_nonneg ‖v‖).trans hv)).elim) (empty_subset _)
    simp [he, max_eq_right (le_of_not_ge ht)]

theorem slab_volume (a b s : ℝ) :
    volume.real (slab a b s) = Real.pi * ∫ x in Icc a b, max (s-x^2) 0 := by
  classical
  have hs : MeasurableSet (slab a b s) := by
    exact ((measurableSet_Icc.preimage measurable_fst).inter
      (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.norm.pow 2)) continuous_const).measurableSet)
  have he : volume (slab a b s) = ∫⁻ x in Icc a b,
      ENNReal.ofReal (max (s-x^2) 0) * ENNReal.ofReal Real.pi := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hs, ← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx]
      convert disk_volume (s-x^2) using 2
      ext v
      change (x ∈ Icc a b ∧ x^2 + ‖v‖^2 ≤ s) ↔ ‖v‖^2 ≤ s-x^2
      rw [and_iff_right hx, le_sub_iff_add_le, add_comm]
    · rw [indicator_of_not_mem hx]
      change volume {v : Plane | x ∈ Icc a b ∧ x^2 + ‖v‖^2 ≤ s} = 0
      simp only [hx, false_and, setOf_false, measure_empty]
  rw [measureReal_def, he, lintegral_mul_const' _ _ (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]
  congr 1
  have h := integral_toReal (μ := (volume : Measure ℝ).restrict (Icc a b))
    (f := fun x : ℝ => ENNReal.ofReal (max (s-x^2) 0))
    (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
  simpa only [ENNReal.toReal_ofReal (le_max_right _ _)] using h.symm

theorem slab_convex (a b : ℝ) :
    ConvexOn ℝ univ (fun s => volume.real (slab a b s)) := by
  simp only [slab_volume]
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; simp⟩
  have h := WedgeMixture.integral_convex ((volume : Measure ℝ).restrict (Icc a b))
    (fun x : ℝ => x^2) (by fun_prop) sq_nonneg (p:=1) (by norm_num)
  simpa [WedgeMixture.profile, smul_eq_mul] using h.smul Real.pi_pos.le

#print axioms slab_volume
#print axioms slab_convex
end WedgeSlab
