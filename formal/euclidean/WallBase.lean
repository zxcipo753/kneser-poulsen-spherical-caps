import WallCoordinates
import WallGeometry
import WedgeSlab

/-! All offsets and all normal vectors, including identically zero constraints.
The remaining analytic input is the convexity of the canonical two-plane wedge. -/
noncomputable section
open MeasureTheory Set Real
open scoped InnerProductSpace ENNReal
namespace WallSlicing

theorem disk_convex : WallConvex 2 0 := by
  intro n b
  have he s : region n b s = {v : E 2 | ‖v‖^2 ≤ s} := by ext x; simp [region]
  have hf := ((convexOn_id (𝕜 := ℝ) (s := (univ : Set ℝ)) convex_univ).sup
    (convexOn_const (0 : ℝ) convex_univ)).smul pi_pos.le
  simp only [measureReal_def, he, WedgeSlab.disk_volume, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (le_max_right _ _), ENNReal.toReal_ofReal pi_pos.le]
  simpa [smul_eq_mul, mul_comm] using hf

theorem degenerate_two (n : Fin 2 → E 3) (b : Fin 2 → ℝ) (i j : Fin 2)
    (hij : ∀ k, k = i ∨ k = j) (hn : n i = 0) :
    ConvexOn ℝ univ (fun s => volume.real (region n b s)) := by
  by_cases hb : b i ≤ 0
  · let n' := fun _ : Fin 1 => n j
    let b' := fun _ : Fin 1 => b j
    have he s : region n b s = region n' b' s := by
      ext x
      constructor
      · intro ⟨h,h'⟩
        exact ⟨h,fun _ => h' j⟩
      · intro ⟨h,h'⟩
        refine ⟨h, fun k => ?_⟩
        rcases hij k with rfl|rfl
        · simpa [hn] using hb
        · exact h' 0
    simpa only [he] using (eliminate_one disk_convex) n' b'
  · have he s : region n b s = ∅ := by
      apply subset_empty_iff.mp
      intro x hx
      exact hb (by simpa [hn] using hx.2 i)
    simpa only [he, measureReal_empty] using
      (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (univ : Set ℝ)))

theorem three_from_canonical
    (hw : ∀ a b α : ℝ, α ∈ Icc 0 π →
      ConvexOn ℝ univ (fun s : ℝ => volume.real (WedgePolar.wedge a b α s))) :
    WallConvex 3 2 := by
  intro n b
  by_cases hn₀ : n 0 = 0
  · exact degenerate_two n b 0 1 (by intro k; fin_cases k <;> simp) hn₀
  by_cases hn₁ : n 1 = 0
  · exact degenerate_two n b 1 0 (by intro k; fin_cases k <;> simp) hn₁
  obtain ⟨α,hα,he⟩ := two_cut_wedge n b hn₀ hn₁
  simpa only [measureReal_def, he] using hw (b 0/‖n 0‖) (b 1/‖n 1‖) α hα

theorem all_walls_from_canonical
    (hw : ∀ a b α : ℝ, α ∈ Icc 0 π →
      ConvexOn ℝ univ (fun s : ℝ => volume.real (WedgePolar.wedge a b α s)))
    {m k : ℕ} (hm : 3 ≤ m) (hk : k < m) (n : Fin k → E m) (b : Fin k → ℝ)
    (c : E m) : ConvexOn ℝ univ (fun s : ℝ => volume.real
      {x : E m | dist x c ^ 2 ≤ s ∧ ∀ i, b i ≤ inner (n i) x}) :=
  translated_convex (wall_convex_at_most (three_from_canonical hw) hm hk) n b c

#print axioms all_walls_from_canonical
end WallSlicing
