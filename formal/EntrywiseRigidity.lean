import Mathlib.Tactic

noncomputable section
open Set
namespace CurvedKP

private theorem bounded_additive_ray (g : ℝ → ℝ)
    (bound : ∀ x, 0≤x → g x ∈ Icc (0:ℝ) x)
    (add : ∀ x y, 0≤x → 0≤y → g (x+y)=g x+g y) :
    ∀ x, 0≤x → g x=x*g 1 := by
  have zero : g 0=0 := le_antisymm (bound 0 le_rfl).2 (bound 0 le_rfl).1
  have mult (n : ℕ) (x : ℝ) (hx : 0≤x) : g ((n:ℝ)*x)=(n:ℝ)*g x := by
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add _ _ (by positivity) hx,ih]
      ring
  have coeff := bound 1 zero_le_one
  intro x hx
  have approx (n : ℕ) : |(n:ℝ)*(g x-x*g 1)| ≤ 1 := by
    let k := ⌊(n:ℝ)*x⌋₊
    let u := (n:ℝ)*x-(k:ℝ)
    have hu : 0≤u := sub_nonneg.mpr (Nat.floor_le (by positivity : 0≤(n:ℝ)*x))
    have hu' : u≤1 := by dsimp [u,k]; linarith [Nat.lt_floor_add_one ((n:ℝ)*x)]
    have split : (n:ℝ)*x=(k:ℝ)+u := by dsimp [u]; ring
    have kg : g (k:ℝ)=(k:ℝ)*g 1 := by simpa using mult k 1 zero_le_one
    have decomp : (n:ℝ)*g x=(k:ℝ)*g 1+g u := by
      rw [← mult n x hx,split,add _ _ (by positivity) hu,kg]
    have eq : (n:ℝ)*(g x-x*g 1)=g u-u*g 1 := by
      rw [mul_sub,← mul_assoc,split,add_mul,decomp]; ring
    rw [eq,abs_le]
    have gu := bound u hu
    have p := mul_nonneg hu coeff.1
    have q := mul_le_mul_of_nonneg_left coeff.2 hu
    constructor <;> linarith [gu.1,gu.2]
  by_contra h
  have nonzero : 0 < |g x-x*g 1| := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/|g x-x*g 1|)
  have tooLarge := (div_lt_iff₀ nonzero).mp hn
  have small := approx n
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at small
  linarith

/-- The two equalities supplied by the four-point fixed-midpoint configurations
force an entrywise interpolator to be affine with one common coefficient.
Pointwise bounds suffice. No continuity of the rule in its inputs is assumed. -/
theorem entrywise_rule_rigid (F : ℝ → ℝ → ℝ)
    (between : ∀ a b, 1≤a → a≤b → F a b ∈ Icc a b)
    (scale : ∀ a v, 1≤a → 1≤v → F a (a*v)=a*F 1 v)
    (anchor : ∀ x y, 1≤x → 1≤y → ∃ c : ℝ, 0<c ∧
      1≤c ∧ F c (c*x)+F c (c*y)=2*c*F 1 ((x+y)/2)) :
    ∃ l ∈ Icc (0:ℝ) 1, ∀ a b, 1≤a → a≤b → F a b=a+l*(b-a) := by
  have mid (x y : ℝ) (hx : 1≤x) (hy : 1≤y) :
      F 1 x+F 1 y=2*F 1 ((x+y)/2) := by
    obtain ⟨c,hc,h₁,id⟩ := anchor x y hx hy
    rw [scale _ _ h₁ hx,scale _ _ h₁ hy] at id
    apply mul_left_cancel₀ hc.ne' (a:=c)
    linarith only [id, mul_add c (F 1 x) (F 1 y),
      show c*(2*F 1 ((x+y)/2))=2*c*F 1 ((x+y)/2) by ring]
  let g := fun z => F 1 (1+z)-1
  have bounds (x : ℝ) (hx : 0≤x) : g x ∈ Icc (0:ℝ) x := by
    have h := between 1 (1+x) le_rfl (by linarith)
    dsimp [g]; exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have gzero : g 0=0 := le_antisymm (bounds 0 le_rfl).2 (bounds 0 le_rfl).1
  have gm (x y : ℝ) (hx : 0≤x) (hy : 0≤y) : g x+g y=2*g ((x+y)/2) := by
    have h := mid (1+x) (1+y) (by linarith) (by linarith)
    rw [show (1+x+(1+y))/2=1+(x+y)/2 by ring] at h
    dsimp [g]; linarith
  have add (x y : ℝ) (hx : 0≤x) (hy : 0≤y) : g (x+y)=g x+g y := by
    have h := gm (x+y) 0 (add_nonneg hx hy) le_rfl
    rw [gzero,add_zero,add_zero] at h
    exact h.trans (gm x y hx hy).symm
  refine ⟨g 1,bounds 1 zero_le_one,?_⟩
  intro a b ha hab
  have hp : 0<a := lt_of_lt_of_le zero_lt_one ha
  have ratio : 1≤b/a := (one_le_div hp).mpr hab
  have h := bounded_additive_ray g bounds add (b/a-1) (sub_nonneg.mpr ratio)
  change F 1 (1+(b/a-1))-1=(b/a-1)*g 1 at h
  rw [show 1+(b/a-1)=b/a by ring] at h
  have scaled := scale a (b/a) ha ratio
  rw [show a*(b/a)=b by field_simp] at scaled
  rw [scaled,show F 1 (b/a)=1+(b/a-1)*g 1 by linarith only [h]]
  field_simp [hp.ne']
  ring

#print axioms entrywise_rule_rigid
end CurvedKP
