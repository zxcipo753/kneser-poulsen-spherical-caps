import ArcOverlap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-! Trigonometric equivalence between the excess-overlap angle and the radial cutoff. -/
noncomputable section
open Real Set
namespace WedgeThreshold

theorem angular {u v β : ℝ} (hu : u ∈ Icc 0 π) (hv : v ∈ Icc 0 π)
    (hβ : β ∈ Icc 0 π) :
    (|u-v| < β ∧ β < min (u+v) (2*π-(u+v))) ↔
    (cos (u+v) < cos β ∧ cos β < cos (u-v)) := by
  let k := min (u+v) (2*π-(u+v))
  have hk : k ∈ Icc 0 π := by
    constructor
    · exact le_min (by linarith [hu.1,hv.1]) (by linarith [hu.2,hv.2])
    · dsimp [k]; rcases le_total (u+v) π with h|h
      · exact (min_le_left ..).trans h
      · exact (min_le_right ..).trans (by linarith)
  have hn : |u-v| ∈ Icc 0 π :=
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hu.1,hv.2], by linarith [hu.2,hv.1]⟩⟩
  have hcos : cos k = cos (u+v) := by
    dsimp [k]; rw [min_def]; split_ifs <;> simp [cos_two_pi_sub]
  change _ ∧ β < k ↔ _
  rw [← hcos, ← cos_abs (u-v), Real.strictAntiOn_cos.lt_iff_lt hk hβ, Real.strictAntiOn_cos.lt_iff_lt hβ hn]
  tauto

theorem threshold {r a b u v β : ℝ} (hr : 0 < r) (hu : u ∈ Icc 0 π)
    (hv : v ∈ Icc 0 π) (hβ : β ∈ Ioo 0 π) (ha : r*cos u = a) (hb : r*cos v = b) :
    (|u-v| < β ∧ β < min (u+v) (2*π-(u+v))) ↔
    (a^2+b^2-2*a*b*cos β)/(sin β)^2 < r^2 := by
  have scale (x : ℝ) (hx : x ∈ Icc 0 π) : sqrt (r^2-(r*cos x)^2) = r*sin x := by
    have h : r^2-(r*cos x)^2 = (r*sin x)^2 := by
      nlinarith [congrArg (· * r^2) (sin_sq_add_cos_sq x)]
    rw [h,sqrt_sq (mul_nonneg hr.le (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2))]
  have hsq (x : ℝ) : 0 ≤ r^2-(r*cos x)^2 := by
    nlinarith [sq_nonneg (r*sin x), congrArg (· * r^2) (sin_sq_add_cos_sq x)]
  rw [angular hu hv ⟨hβ.1.le,hβ.2.le⟩, ← ha, ← hb,
    div_lt_iff₀ (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi hβ.1 hβ.2)),
    show sin β ^2 = 1-cos β^2 by linarith [sin_sq_add_cos_sq β],
    ← ArcOverlap.cosine_cutoff r (r*cos u) (r*cos v) (cos β) hr (hsq _) (hsq _), scale u hu, scale v hv,
    cos_add, cos_sub, abs_lt]
  have hr2 := sq_pos_of_pos hr
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · nlinarith [mul_lt_mul_of_pos_right h1 hr2]
    · nlinarith [mul_lt_mul_of_pos_right h2 hr2]
  · rintro ⟨h1,h2⟩
    constructor
    · apply lt_of_mul_lt_mul_right (a:=r^2) _ hr2.le
      nlinarith
    · apply lt_of_mul_lt_mul_right (a:=r^2) _ hr2.le
      nlinarith

#print axioms threshold
end WedgeThreshold
