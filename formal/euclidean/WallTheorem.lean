import WallBase
import WallPower
import WedgeConvex

/-! Convexity in squared radius of a Euclidean ball clipped by fewer affine
half-spaces than the dimension, and of the clipped power-diagram walls. -/
noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace ENNReal
namespace WallSlicing

theorem clipped_ball_convex {m k : ℕ} (hm : 3 ≤ m) (hk : k < m)
    (n : Fin k → E m) (b : Fin k → ℝ) (c : E m) :
    ConvexOn ℝ univ (fun s : ℝ => volume.real
      {x : E m | dist x c ^ 2 ≤ s ∧ ∀ i, b i ≤ inner (n i) x}) :=
  all_walls_from_canonical WedgeConvex.canonical hm hk n b c

theorem power_wall_convex {m k : ℕ} (hm : 3 ≤ m) (hk : k < m)
    (a : E (m+1)) (r : ℝ) (p : Fin k → E (m+1)) (rp : Fin k → ℝ)
    (R : E (m+1) ≃ₗᵢ[ℝ] E (m+1)) (h : ℝ) (far : Bool) :
    ConvexOn ℝ univ (fun s : ℝ => volume.real (cutSlice a r p rp R h far s)) :=
  cutSlice_convex (wall_convex_at_most (three_from_canonical WedgeConvex.canonical) hm hk)
    a r p rp R h far

#print axioms clipped_ball_convex
#print axioms power_wall_convex
end WallSlicing
