import CurvedCore
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open Matrix Set WallSlicing
open scoped RealInnerProductSpace
namespace CurvedKP

def motionTime (t : ℝ) := (1-Real.cos (Real.pi*t))/2
private theorem time_mem (t : ℝ) : motionTime t ∈ Icc (0:ℝ) 1 := by
  unfold motionTime
  constructor <;> linarith [Real.neg_one_le_cos (Real.pi*t),Real.cos_le_one (Real.pi*t)]

private theorem time_derivative (t : ℝ) :
    HasDerivAt motionTime (Real.pi*Real.sin (Real.pi*t)/2) t := by
  have d := ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_id' t).const_mul Real.pi)).const_sub 1
  convert d.div_const 2 using 1; dsimp [motionTime,Function.comp_def]; ring

/-- A globally C¹ unit-vector motion realizing the normalized positive definite
pencil. Time runs from zero to one over [0,1]. No continuation of Cholesky
past a singular time is required. The last clause is the differential form
of pairwise expansion used by the shell comparison. -/
theorem spherical_unit_motion {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (ha : A.PosSemidef) (hb : B.PosSemidef) (da : ∀ i, A i i = 1) (db : ∀ i, B i i = 1)
    (order : ∀ i j, B i j ≤ A i j) {ε : ℝ} (he : 0 < ε) :
    ∃ p v : Fin n → ℝ → E n,
      (∀ i t, HasDerivAt (p i) (v i t) t) ∧ (∀ i, Continuous (v i)) ∧
      (∀ i t, ‖p i t‖ = 1) ∧ (∀ i t, inner (p i t) (v i t)=(0:ℝ)) ∧
      (∀ i j t, (inner (p i t) (p j t) : ℝ) =
        ((1-motionTime t)*A i j+motionTime t*B i j+if i=j then ε else 0)/(1+ε)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ i j, inner (p j t) (v i t)+inner (p i t) (v j t) ≤ (0:ℝ)) := by
  let M := fun t => RegularizedGram.pencil A B ε (motionTime t)
  obtain ⟨R,cr,fac⟩ := RegularizedGram.cholesky n M univ (by
    intro i j
    change ContDiffOn ℝ 1 (fun t : ℝ => (1-motionTime t)*A i j+motionTime t*B i j+
      Matrix.diagonal (fun _ : Fin n => ε) i j) _
    have hcos : ContDiff ℝ 1 (fun t : ℝ => Real.cos (Real.pi*t)) := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    apply ContDiff.contDiffOn
    unfold motionTime
    fun_prop (disch := first | assumption | norm_num)) (fun t _ => RegularizedGram.pencil_pos ha hb he (time_mem t))
  let col := fun i t => (WithLp.equiv 2 (Fin n → ℝ)).symm (fun j => R t j i)
  let s := (Real.sqrt (1+ε))⁻¹
  let p := fun i t => s • col i t
  let v := fun i => deriv (p i)
  have cp (i : Fin n) : ContDiff ℝ 1 (p i) := by
    apply contDiff_const.smul
    exact (contDiff_piLp 2).mpr (fun j => contDiffOn_univ.mp (cr j i))
  have dp (i : Fin n) (t : ℝ) : HasDerivAt (p i) (v i t) t := ((cp i).differentiable le_rfl t).hasDerivAt
  have ctime (t : ℝ) := time_derivative t
  have pos : 0 < 1+ε := by linarith
  have sc : s*s = (1+ε)⁻¹ := by
    dsimp [s]; rw [← _root_.mul_inv_rev,← sq,Real.sq_sqrt pos.le]
  have gram (i j : Fin n) (t : ℝ) :
      (inner (p i t) (p j t) : ℝ) =
        ((1-motionTime t)*A i j+motionTime t*B i j+if i=j then ε else 0)/(1+ε) := by
    have cols : (inner (col i t) (col j t):ℝ) = ((R t).transpose*R t) i j := by
      simp [col,PiLp.inner_apply,Matrix.mul_apply,mul_comm]
    change inner (s • col i t) (s • col j t) = _
    rw [real_inner_smul_left,real_inner_smul_right,←mul_assoc,sc,cols,fac t (mem_univ t)]
    change (1+ε)⁻¹ * ((1-motionTime t)*A i j+motionTime t*B i j+
      Matrix.diagonal (fun _ : Fin n => ε) i j) = _
    by_cases h : i=j <;> simp [h,Matrix.diagonal_apply,div_eq_mul_inv,mul_comm]
  have dgram (i j : Fin n) (t : ℝ) : inner (p j t) (v i t)+inner (p i t) (v j t) =
      (Real.pi*Real.sin (Real.pi*t)/2)*(B i j-A i j)/(1+ε) := by
    have d₁ := HasDerivAt.inner ℝ (dp i t) (dp j t)
    have right := (((((ctime t).const_sub 1).mul_const (A i j)).add ((ctime t).mul_const (B i j))).add_const
      (if i=j then ε else 0)).div_const (1+ε)
    have same : (fun t => (inner (p i t) (p j t):ℝ)) = _ := funext (gram i j)
    rw [same] at d₁
    have e := d₁.unique right
    rw [real_inner_comm (p j t) (v i t),add_comm] at e
    rw [e]
    ring
  refine ⟨p,v,dp,fun i => (cp i).continuous_deriv le_rfl,?_,?_,gram,?_⟩
  · intro i t
    have h := gram i i t
    rw [real_inner_self_eq_norm_sq,da,db,if_pos rfl] at h
    have e : (1-motionTime t)*1+motionTime t*1+ε=1+ε := by ring
    rw [e,div_self pos.ne'] at h
    nlinarith [norm_nonneg (p i t)]
  · intro i t
    have h := dgram i i t
    rw [db,da,sub_self,mul_zero,zero_div] at h
    linarith
  · intro t ht i j
    rw [dgram]
    have sine := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
      (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht.2)] : Real.pi*t ≤ Real.pi)
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (sub_nonpos.mpr (order i j))) pos.le

#print axioms spherical_unit_motion
end CurvedKP
