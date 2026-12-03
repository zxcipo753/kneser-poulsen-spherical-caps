import CurvedCore

noncomputable section
open Matrix Set
namespace CurvedKP

private theorem scale_psd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : A.PosSemidef) (u : ℝ) (hu : 0 ≤ u) : (u • A).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · change (u • A).conjTranspose = u • A
    rw [Matrix.conjTranspose_smul,star_trivial,ha.1.eq]
  · rw [Matrix.smul_mulVec_assoc,dotProduct_smul]
    exact mul_nonneg hu (ha.2 x)

/-- Exact realization in at most n spatial coordinates, at the endpoints too.
No nonsingularity or perturbation is assumed here. -/
theorem exact_spherical_factor {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (ha : A.PosSemidef) (hb : B.PosSemidef) (da : ∀ i, A i i = 1)
    (db : ∀ i, B i i = 1) (t : ℝ) (ht : t ∈ Icc 0 1) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ,
      R.transpose*R = (1-t) • A + t • B ∧ ∀ i, (R.transpose*R) i i = 1 := by
  have pos := (scale_psd A ha _ (sub_nonneg.mpr ht.2)).add (scale_psd B hb t ht.1)
  obtain ⟨R,hR⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp pos
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hR
  refine ⟨R,hR.symm,fun i => ?_⟩
  rw [← hR]
  change (1-t)*A i i + t*B i i = 1
  rw [da,db]
  ring

/-- With an anchor in its rest frame, the time column and the positive
cosh-distance matrix completely determine the spatial Gram. -/
def anchoredSpatial {ι : Type*} (a : ι → ℝ) (C : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => a i*a j - C i j

/-- Interpolating Lorentz Grams subtracts exactly one positive rank-one term
from the interpolated endpoint spatial Grams. -/
theorem anchored_pencil {ι : Type*} (a b : ι → ℝ) (P Q : Matrix ι ι ℝ) (t : ℝ) (i j : ι) :
    anchoredSpatial (fun i => (1-t)*a i+t*b i) ((1-t) • P+t • Q) i j =
      (1-t)*anchoredSpatial a P i j+t*anchoredSpatial b Q i j -
        t*(1-t)*(b i-a i)*(b j-a j) := by
  change ((1-t)*a i+t*b i)*((1-t)*a j+t*b j)-((1-t)*P i j+t*Q i j) = _
  unfold anchoredSpatial
  ring

/-- A finite-dimensional certificate for all interpolation times, in a
single test direction. a and b are the two endpoint spatial norms. -/
theorem pencil_direction_criterion (a b v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∀ t ∈ Icc (0:ℝ) 1, 0 ≤ (1-t)*a^2+t*b^2-t*(1-t)*v^2) ↔ |v| ≤ a+b := by
  constructor
  · intro h
    by_cases h0 : a+b=0
    · have za : a=0 := by linarith
      have zb : b=0 := by linarith
      have hmid := h (1/2) ⟨by norm_num,by norm_num⟩
      rw [za,zb] at hmid ⊢
      have : v=0 := by nlinarith [sq_nonneg v]
      simp [this]
    · have H : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h0)
      by_cases ab : 0 < a*b
      · have t := h (a/(a+b)) ⟨div_nonneg ha H.le,(div_le_one H).2 (by linarith)⟩
        have id' : (a+b)^2 * ((1-a/(a+b))*a^2+a/(a+b)*b^2-a/(a+b)*(1-a/(a+b))*v^2)
            = (a*b)*((a+b)^2-v^2) := by field_simp; ring
        have hsq := nonneg_of_mul_nonneg_right (id' ▸ mul_nonneg (sq_nonneg _) t) ab
        exact (sq_le_sq₀ (abs_nonneg _) H.le).mp (by simpa [sq_abs] using sub_nonneg.mp hsq)
      · have result (a b : ℝ) (hb₀ : 0 ≤ b) (za : a=0)
            (all : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ (1-t)*a^2+t*b^2-t*(1-t)*v^2) :
            |v| ≤ a+b := by
          subst a
          by_contra! bad
          have vv : b^2<v^2 := by simpa [sq_abs] using (sq_lt_sq₀ hb₀ (abs_nonneg _)).2 (by simpa using bad)
          by_cases bz : b=0
          · have mid := all (1/2) ⟨by norm_num,by norm_num⟩
            rw [bz] at mid vv
            nlinarith
          · let t := (v^2-b^2)/(2*v^2)
            have vpos : 0 < v^2 := lt_of_le_of_lt (sq_nonneg _) vv
            have tp : 0<t := div_pos (sub_pos.mpr vv) (by positivity)
            have ts : t ≤ 1 := (div_le_one (by positivity : 0<(2:ℝ)*v^2)).2 (by nlinarith)
            have mid := all t ⟨tp.le,ts⟩
            have ident : t*v^2=(v^2-b^2)/2 := by dsimp [t]; field_simp; ring
            have key : 0 ≤ t * (b^2-v^2+t*v^2) := by nlinarith only [mid]
            have := nonneg_of_mul_nonneg_right key tp
            linarith
        rcases mul_eq_zero.mp (le_antisymm (le_of_not_gt ab) (mul_nonneg ha hb)) with za|zb
        · exact result a b hb za h
        · rw [add_comm]
          apply result b a ha zb
          intro t ht
          have := h (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
          linarith only [this]
  · intro hv t ht
    have hv' := (sq_le_sq₀ (abs_nonneg v) (add_nonneg ha hb)).2 hv
    rw [sq_abs] at hv'
    have mult := mul_le_mul_of_nonneg_left hv' (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
    nlinarith only [mult,sq_nonneg ((1-t)*a-t*b)]


/-- A complete all-times PSD test for the rank-one correction. The two square
roots are endpoint spatial norms. Applied to the time-column difference, this
tests representability of the entire straight hyperbolic pencil. -/
theorem pencil_psd_iff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (v : Fin n → ℝ) :
    (∀ t ∈ Icc (0:ℝ) 1, ((1-t) • A+t • B-(t*(1-t)) • vecMulVec v v).PosSemidef) ↔
      ∀ x, |x ⬝ᵥ v| ≤ Real.sqrt (x ⬝ᵥ (A *ᵥ x)) + Real.sqrt (x ⬝ᵥ (B *ᵥ x)) := by
  have herm : (vecMulVec v v).IsHermitian := by
    ext i j
    simp [vecMulVec_apply,Matrix.conjTranspose_apply,mul_comm]
  have q (x : Fin n → ℝ) (t : ℝ) :
      star x ⬝ᵥ (((1-t) • A+t • B-(t*(1-t)) • vecMulVec v v) *ᵥ x) =
        (1-t)*(x ⬝ᵥ (A *ᵥ x))+t*(x ⬝ᵥ (B *ᵥ x))-t*(1-t)*(x ⬝ᵥ v)^2 := by
    have mv : (vecMulVec v v) *ᵥ x = (v ⬝ᵥ x) • v := by
      funext i
      simp [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]
    rw [star_trivial,sub_mulVec,add_mulVec,smul_mulVec_assoc,smul_mulVec_assoc,smul_mulVec_assoc,
      dotProduct_sub,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,
      mv,dotProduct_smul,dotProduct_comm v x]
    simp [smul_eq_mul,pow_two,mul_assoc]
  have qa (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by simpa using hA.2 x
  have qb (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (B *ᵥ x) := by simpa using hB.2 x
  have equival (x : Fin n → ℝ) := pencil_direction_criterion
    (Real.sqrt (x ⬝ᵥ (A *ᵥ x))) (Real.sqrt (x ⬝ᵥ (B *ᵥ x))) (x ⬝ᵥ v)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  simp only [Real.sq_sqrt (qa _), Real.sq_sqrt (qb _)] at equival
  constructor
  · intro h x
    exact (equival x).mp (fun t ht => q x t ▸ (h t ht).2 x)
  · intro h t ht
    refine ⟨?_, fun x => (q x t).symm ▸ (equival x).mpr (h x) t ht⟩
    apply IsHermitian.sub ((scale_psd A hA _ (sub_nonneg.mpr ht.2)).1.add (scale_psd B hB _ ht.1).1)
    change ((t*(1-t)) • vecMulVec v v).conjTranspose = _
    rw [Matrix.conjTranspose_smul,star_trivial,herm.eq]


/-- Every interior time fails for the explicit collinear endpoints, in every
ambient dimension. The excess over the triangle bound is 49 t(1-t)/32. -/
theorem lorentz_pencil_interior_impossible {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    let C := (1-t)*(5/4)+t*(17/8)
    ¬ ∃ u v : E, ‖u‖^2=C^2-1 ∧ ‖v‖^2=C^2-1 ∧
      C^2-inner u v=(1-t)*(17/8)+t*(257/32) := by
  dsimp only
  rintro ⟨u,v,hu,hv,he⟩
  have bound := lorentz_triangle_bound u v _ hu hv
  rw [he] at bound
  nlinarith [mul_pos ht.1 (sub_pos.mpr ht.2)]

#print axioms lorentz_pencil_interior_impossible

#print axioms pencil_psd_iff

#print axioms exact_spherical_factor
#print axioms anchored_pencil
#print axioms pencil_direction_criterion
end CurvedKP
