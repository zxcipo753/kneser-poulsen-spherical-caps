import WedgePolar
import ArcOverlap

/-! Lebesgue angular measure of the intersection of two circular arcs. -/
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal
namespace WedgeArcs

def overlap (u v d : ℝ) : Set ℝ := Icc (max (-u) (d-v)) (min u (d+v))

theorem line_overlap {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (d : ℝ) :
    volume.real (overlap u v d) = ArcOverlap.lineOverlap (u+v) |u-v| |d| := by
  simp only [overlap, volume_real_Icc, ArcOverlap.lineOverlap, abs_eq_max_neg, max_def, min_def]
  split_ifs <;> linarith

theorem arc_iff {u θ : ℝ} (hu : u ∈ Icc 0 π) (hθ : θ ∈ Icc (-π) π) :
    cos u ≤ cos θ ↔ -u ≤ θ ∧ θ ≤ u := by
  rw [← cos_abs θ, ← abs_le]
  exact Real.strictAntiOn_cos.le_iff_le hu ⟨abs_nonneg _, abs_le.mpr hθ⟩

theorem wrapped {v θ α : ℝ} (hv : v ∈ Icc 0 π) (hθ : θ ∈ Icc (-π) π)
    (hα : α ∈ Icc 0 π) :
    cos v ≤ cos (θ-α) ↔
    (α-v ≤ θ ∧ θ ≤ α+v) ∨ (α-2*π-v ≤ θ ∧ θ ≤ α-2*π+v) := by
  rcases hv with ⟨hv,hv'⟩
  rcases hθ with ⟨hθ,hθ'⟩
  rcases hα with ⟨hα,hα'⟩
  by_cases h : -π ≤ θ-α
  · rw [arc_iff ⟨hv,hv'⟩ ⟨h,by linarith⟩]
    constructor
    · intro ⟨h1,h2⟩; exact Or.inl ⟨by linarith, by linarith⟩
    · rintro (⟨h1,h2⟩|⟨h1,h2⟩) <;> constructor <;> linarith
  · rw [← cos_add_two_pi (θ-α), arc_iff ⟨hv,hv'⟩ ⟨by linarith [pi_pos],by linarith⟩]
    constructor
    · intro ⟨h1,h2⟩; exact Or.inr ⟨by linarith, by linarith⟩
    · rintro (⟨h1,h2⟩|⟨h1,h2⟩) <;> constructor <;> linarith

def circle (u v α : ℝ) : Set ℝ :=
  {θ | cos u ≤ cos θ ∧ cos v ≤ cos (θ-α)} ∩ Ioo (-π) π

theorem circle_volume {u v α : ℝ} (hu : u ∈ Icc 0 π) (hv : v ∈ Icc 0 π)
    (hα : α ∈ Icc 0 π) :
    volume.real (circle u v α) =
      ArcOverlap.lineOverlap (u+v) |u-v| α +
      ArcOverlap.lineOverlap (u+v) |u-v| (2*π-α) := by
  let A := overlap u v α
  let B := overlap u v (α-2*π)
  have sets : circle u v α =ᵐ[volume] (A ∪ B : Set ℝ) := by
    filter_upwards [Ioo_ae_eq_Icc (μ:=(volume : Measure ℝ)) (a:= -π) (b:=π)] with θ hθ
    apply propext
    change ((cos u ≤ cos θ ∧ cos v ≤ cos (θ-α)) ∧ θ ∈ Ioo (-π) π) ↔ θ ∈ A ∨ θ ∈ B
    rw [show θ ∈ Ioo (-π) π ↔ θ ∈ Icc (-π) π from Iff.of_eq hθ]
    clear hθ
    by_cases ht : θ ∈ Icc (-π) π
    · simp only [ht, and_true, mem_union, A, B, overlap, mem_Icc, max_le_iff, le_min_iff,
        arc_iff hu ht, wrapped hv ht hα, mem_setOf_eq]
      tauto
    · simp only [ht, and_false, false_iff, mem_union, A, B, overlap, mem_Icc, max_le_iff, le_min_iff]
      rintro (⟨⟨h1,_⟩,h2,_⟩|⟨⟨h1,_⟩,h2,_⟩) <;> exact ht ⟨by linarith [hu.2],by linarith [hu.2]⟩
  have hinter : volume (A ∩ B) = 0 := by
    apply measure_mono_null (t := {α-π}) _ (measure_singleton _)
    intro θ hθ
    obtain ⟨⟨h1,_⟩,⟨_,h2⟩⟩ := hθ
    have hl := (max_le_iff.mp h1).2
    have hr := (le_min_iff.mp h2).2
    exact Set.mem_singleton_iff.mpr (by linarith [hv.2])
  change AEDisjoint volume A B at hinter
  rw [measureReal_congr sets, measureReal_union₀ (t:=B) measurableSet_Icc.nullMeasurableSet hinter
    (h₁:=by simp [A,overlap]) (h₂:=by simp [B,overlap])]
  unfold A B
  rw [line_overlap hu.1 hv.1, line_overlap hu.1 hv.1, abs_of_nonneg hα.1,
    abs_of_nonpos (show α-2*π ≤ 0 by linarith [hα.2,pi_pos])]
  congr 2; ring

theorem circle_excess {u v α : ℝ} (hu : u ∈ Icc 0 π) (hv : v ∈ Icc 0 π)
    (hα : α ∈ Icc 0 π) :
    volume.real (circle u v α) - volume.real (circle u v π) =
      max (min (u+v) (2*π-u-v) - max |u-v| α) 0 := by
  rw [circle_volume hu hv hα, circle_volume hu hv (right_mem_Icc.mpr pi_pos.le)]
  have h1 : |u-v| ≤ u+v := abs_le.mpr ⟨by linarith [hu.1],by linarith [hv.1]⟩
  have h2 : |u-v| ≤ π := abs_le.mpr ⟨by linarith [hu.1,hv.2],by linarith [hu.2,hv.1]⟩
  have h3 : |u-v| ≤ 2*π-(u+v) := abs_le.mpr ⟨by linarith [hv.2],by linarith [hu.2]⟩
  simpa only [show 2*π-π=π by ring, ← two_mul, show 2*π-(u+v)=2*π-u-v by ring] using
    ArcOverlap.circular_excess π (u+v) |u-v| α hα.2 h1 h2 h3

#print axioms circle_excess
end WedgeArcs
