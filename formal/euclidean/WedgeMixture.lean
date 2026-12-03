import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Convexity of the positive-part power mixtures arising from a truncated ball. -/

noncomputable section
open Set MeasureTheory

namespace WedgeMixture

/-- A radial profile after a squared-radius threshold. -/
def profile (p s t : ℝ) := (max (s-t) 0) ^ p

theorem profile_convex {p : ℝ} (hp : 1 ≤ p) (t : ℝ) :
    ConvexOn ℝ univ (fun s => profile p s t) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  let u := max (x-t) 0
  let v := max (y-t) 0
  have hu : 0 ≤ u := le_max_right _ _
  have hv : 0 ≤ v := le_max_right _ _
  have hL : a*x+b*y-t ≤ a*u+b*v := by
    calc a*x+b*y-t = a*(x-t)+b*(y-t) := by nlinarith [congrArg (· * t) hab]
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  have hR := max_le hL (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv))
  exact (Real.rpow_le_rpow (le_max_right _ _) hR (by linarith)).trans
    ((convexOn_rpow hp).2 hu hv ha hb hab)

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
variable (T : X → ℝ) (hT : Measurable T) (hT0 : ∀ x, 0 ≤ T x)

include hT hT0

theorem integrable_profile (p : ℝ) (hp : 1 ≤ p) (s : ℝ) :
    Integrable (fun x => profile p s (T x)) μ := by
  apply (integrable_const (μ := μ) (c := (max s 0)^p)).mono'
  · unfold profile; exact (((measurable_const.sub hT).max measurable_const).pow measurable_const).aestronglyMeasurable
  · apply ae_of_all
    intro x
    unfold profile
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right _ (by linarith [hT0 x]))
      (by linarith)

theorem integral_convex {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ univ (fun s => ∫ x, profile p s (T x) ∂μ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  have hx := integrable_profile μ T hT hT0 p hp x
  have hy := integrable_profile μ T hT hT0 p hp y
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hx.const_mul a) (hy.const_mul b)]
  apply integral_mono (integrable_profile μ T hT hT0 p hp _) ((hx.const_mul _).add (hy.const_mul _))
  intro z
  exact (profile_convex hp (T z)).2 (mem_univ x) (mem_univ y) ha hb hab

#print axioms integral_convex
end WedgeMixture
