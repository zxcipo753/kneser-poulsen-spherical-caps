import WallSlicing

/-! Fewer cuts are obtained by padding with the tautological half-space.
Translating the ball changes each affine offset by the normal's value
at the center. -/
noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace ENNReal
namespace WallSlicing

theorem fewer_cuts {m k l : ℕ} (hw : WallConvex m l) (hk : k ≤ l) : WallConvex m k := by
  intro n b
  let n' := fun i : Fin l => if h : i.val < k then n ⟨i.val,h⟩ else 0
  let b' := fun i : Fin l => if h : i.val < k then b ⟨i.val,h⟩ else 0
  have he s : region n' b' s = region n b s := by
    ext x
    constructor
    · intro ⟨hs,h⟩
      exact ⟨hs, fun i => by simpa [n',b',i.isLt] using h (i.castLE hk)⟩
    · intro ⟨hs,h⟩
      refine ⟨hs,fun i => ?_⟩
      by_cases hi : i.val < k
      · simpa [n', b', hi] using h ⟨i.val,hi⟩
      · simp [n',b',hi]
  simpa only [he] using hw n' b'

theorem wall_convex_at_most (base : WallConvex 3 2) {m k : ℕ} (hm : 3 ≤ m) (hk : k < m) :
    WallConvex m k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact fewer_cuts (reduce_to_three base l) (by omega)

/-- Real Euclidean volume convexity with an arbitrary ball center. -/
theorem translated_convex {m k} (hw : WallConvex m k) (n : Fin k → E m) (b : Fin k → ℝ)
    (c : E m) : ConvexOn ℝ univ (fun s : ℝ => volume.real
      {x : E m | dist x c ^ 2 ≤ s ∧ ∀ i, b i ≤ inner (n i) x}) := by
  let g := fun x : E m => x - c
  let b' := fun i => b i - (inner (n i) c : ℝ)
  have hg : MeasurePreserving g := measurePreserving_sub_right volume c
  have he s : g ⁻¹' region n b' s = {x : E m | dist x c^2 ≤ s ∧ ∀ i, b i ≤ inner (n i) x} := by
    ext x
    simp only [g, region, mem_preimage, mem_setOf_eq, dist_eq_norm, b', inner_sub_right, sub_le_sub_iff_right]
  have hv s := hg.measure_preimage (region_measurable n b' s).nullMeasurableSet
  simpa only [measureReal_def, ← he, hv] using hw n b'

#print axioms wall_convex_at_most
#print axioms translated_convex
end WallSlicing
