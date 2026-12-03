import WedgeArcs
import WedgeThreshold

/-! Exact angular gain of two tilted planar half-spaces over the opposite pair. -/
noncomputable section
open Real Set MeasureTheory
namespace WedgeExcess

def cutoff (a b β : ℝ) := (a^2+b^2-2*a*b*cos β)/(sin β)^2

theorem cutoff_lower (a b : ℝ) {β : ℝ} (hβ : β ∈ Ioo 0 π) :
    a^2 ≤ cutoff a b β ∧ b^2 ≤ cutoff a b β := by
  have hd := sq_pos_of_pos (sin_pos_of_pos_of_lt_pi hβ.1 hβ.2)
  have hs : sin β^2 = 1-cos β^2 := by linarith [sin_sq_add_cos_sq β]
  unfold cutoff
  rw [le_div_iff₀ hd, le_div_iff₀ hd, hs]
  exact ⟨by nlinarith [sq_nonneg (b-a*cos β)], by nlinarith [sq_nonneg (a-b*cos β)]⟩

def window (a b α r : ℝ) := WedgePolar.angles a b α r ∩ Ioo (-π) π

def gain (a b α r : ℝ) := {β ∈ Ioo α π | cutoff a b β < r^2}

theorem regular {r a b α : ℝ} (hr : 0 < r) (ha : a ∈ Icc (-r) r)
    (hb : b ∈ Icc (-r) r) (hα : α ∈ Icc 0 π) :
    volume.real (window a b α r) - volume.real (window a b π r) =
    volume.real (gain a b α r) := by
  let u := arccos (a/r)
  let v := arccos (b/r)
  have hu : u ∈ Icc 0 π := ⟨arccos_nonneg _, arccos_le_pi _⟩
  have hv : v ∈ Icc 0 π := ⟨arccos_nonneg _, arccos_le_pi _⟩
  have hcos (z : ℝ) (hz : z ∈ Icc (-r) r) : r*cos (arccos (z/r)) = z := by
    rw [cos_arccos ((le_div_iff₀ hr).mpr (by linarith [hz.1])) ((div_le_iff₀ hr).mpr (by linarith [hz.2]))]
    field_simp
  have hw (γ : ℝ) : window a b γ r = WedgeArcs.circle u v γ := by
    ext θ
    apply and_congr_left'
    change (a ≤ r*cos θ ∧ b ≤ r*cos (θ-γ)) ↔ cos u ≤ cos θ ∧ cos v ≤ cos (θ-γ)
    calc _ ↔ r*cos u ≤ r*cos θ ∧ r*cos v ≤ r*cos (θ-γ) := by
           rw [show r*cos u=a from hcos a ha,show r*cos v=b from hcos b hb]
         _ ↔ _ := by simp only [mul_le_mul_left hr]
  rw [hw, hw, WedgeArcs.circle_excess hu hv hα]
  have hk : min (u+v) (2*π-(u+v)) ≤ π := by
    rcases le_total (u+v) π with h|h
    · exact (min_le_left ..).trans h
    · exact (min_le_right ..).trans (by linarith)
  have hg : gain a b α r = Ioo (max |u-v| α) (min (u+v) (2*π-(u+v))) := by
    ext β
    change (β ∈ Ioo α π ∧ cutoff a b β < r^2) ↔ _
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      have hh := (WedgeThreshold.threshold hr hu hv ⟨hα.1.trans_lt h1,h2⟩ (hcos a ha) (hcos b hb)).mpr h3
      exact ⟨max_lt hh.1 h1,hh.2⟩
    · rintro ⟨h1,h2⟩
      have h3 := (max_lt_iff.mp h1).2
      exact ⟨⟨h3,h2.trans_le hk⟩, (WedgeThreshold.threshold hr hu hv ⟨hα.1.trans_lt h3,h2.trans_le hk⟩ (hcos a ha) (hcos b hb)).mp ⟨(max_lt_iff.mp h1).1,h2⟩⟩
  rw [hg,volume_real_Ioo,show 2*π-(u+v)=2*π-u-v by ring]

theorem all_cuts {r a b α : ℝ} (hr : 0 < r) (hα : α ∈ Icc 0 π) :
    volume.real (window a b α r) - volume.real (window a b π r) =
    volume.real (gain a b α r) := by
  have noGain {z w : ℝ} (hz : r^2 ≤ z^2 ∨ r^2 ≤ w^2) : gain z w α r = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    rintro β ⟨⟨h1,h2⟩,h3⟩
    have h4 := cutoff_lower z w ⟨hα.1.trans_lt h1,h2⟩
    rcases hz with h|h <;> linarith [h4.1,h4.2]
  by_cases htop : r < a ∨ r < b
  · have hw (γ : ℝ) : window a b γ r = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      rintro θ ⟨⟨h1,h2⟩,_⟩
      rcases htop with h|h
      · linarith [mul_le_mul_of_nonneg_left (cos_le_one θ) hr.le]
      · linarith [mul_le_mul_of_nonneg_left (cos_le_one (θ-γ)) hr.le]
    have hsq : r^2 ≤ a^2 ∨ r^2 ≤ b^2 := htop.imp (fun h => by nlinarith) (fun h => by nlinarith)
    simp [hw,noGain hsq]
  · push_neg at htop
    let A := max (-r) a
    let B := max (-r) b
    have hA : A ∈ Icc (-r) r := ⟨le_max_left _ _,max_le (by linarith) htop.1⟩
    have hB : B ∈ Icc (-r) r := ⟨le_max_left _ _,max_le (by linarith) htop.2⟩
    have hc (θ : ℝ) : -r ≤ r*cos θ := by
      linarith [mul_le_mul_of_nonneg_left (neg_one_le_cos θ) hr.le]
    have hw (γ : ℝ) : window A B γ r = window a b γ r := by
      ext θ
      simp only [window,WedgePolar.angles,mem_inter_iff,mem_setOf_eq,A,B,max_le_iff,hc,true_and]
    have h := regular hr hA hB hα
    rw [hw,hw] at h
    rw [h]
    by_cases hlow : -r ≤ a ∧ -r ≤ b
    · simp [A,B,max_eq_right hlow.1,max_eq_right hlow.2]
    · push_neg at hlow
      have hh : r^2 ≤ a^2 ∨ r^2 ≤ b^2 := by by_cases ha : -r ≤ a; exact Or.inr (by nlinarith [hlow ha]); exact Or.inl (by nlinarith)
      have hh' : r^2 ≤ A^2 ∨ r^2 ≤ B^2 := by
        by_cases ha : -r ≤ a
        · right; simp [B,max_eq_left (hlow ha).le]
        · left; simp [A,max_eq_left (le_of_not_ge ha)]
      rw [noGain hh,noGain hh']

#print axioms all_cuts
end WedgeExcess
