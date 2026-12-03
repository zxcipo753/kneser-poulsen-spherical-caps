import WedgeIdentity
import WedgeOpposite

/-! Convex Lebesgue volume in squared radius for a three-dimensional ball
cut by two arbitrary canonical affine half-spaces. -/
noncomputable section
open Set MeasureTheory Real
namespace WedgeConvex

theorem canonical (a b α : ℝ) (hα : α ∈ Icc 0 π) :
    ConvexOn ℝ univ (fun s : ℝ => volume.real (WedgePolar.wedge a b α s)) := by
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo α π)) := ⟨by simp⟩
  have h := WedgeMixture.integral_convex ((volume : Measure ℝ).restrict (Ioo α π))
    (WedgeExcess.cutoff a b) (WedgeIdentity.cutoff_measurable ..) (WedgeIdentity.cutoff_nonneg a b)
    (p:=3/2) (by norm_num)
  have h' := (WedgeOpposite.opposite_convex a b).add (h.smul (show 0 ≤ (2/3:ℝ) by norm_num))
  simpa only [WedgeIdentity.real_identity a b α _ hα,smul_eq_mul] using h'

#print axioms canonical
end WedgeConvex
