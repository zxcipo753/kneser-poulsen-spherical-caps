import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! A C¹ Cholesky chart on positive definite matrices, with a positive diagonal regularization. -/
noncomputable section
open Set Matrix
open scoped BigOperators Matrix
namespace RegularizedGram

private theorem pivot_pos {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (ha : A.PosDef) :
    0 < A 0 0 := by
  have hn : (Pi.single (0 : Fin (n+1)) (1:ℝ) : Fin (n+1) → ℝ) ≠ 0 := by intro h; simpa using congrFun h 0
  simpa [star_trivial,Matrix.mulVec_single_one,single_dotProduct] using ha.2 _ hn

private def schur {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j=> A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0

private theorem schur_pos {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (ha : A.PosDef) :
    (schur A).PosDef := by
  let B : Matrix (Fin (n+1)) (Fin n) ℝ := fun a j=>Fin.cases
    (-A 0 j.succ/A 0 0) (fun i=>if i=j then 1 else 0) a
  have hinj : Function.Injective B.mulVec := by
    intro x y h
    ext i
    simpa [B,Matrix.mulVec,dotProduct] using congrFun h i.succ
  have hm (i : Fin (n+1)) (j : Fin n) :
      (A*B) i j = A i j.succ - A i 0 * A 0 j.succ / A 0 0 := by
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    simp [B,mul_ite]
    ring
  have hzero (j : Fin n) : (A*B) 0 j = 0 := by rw [hm]; field_simp [(pivot_pos A ha).ne']
  have hid : B.conjTranspose * A * B = schur A := by
    rw [Matrix.mul_assoc]
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_succ,hzero,mul_zero,zero_add]
    simp [B,Matrix.conjTranspose_apply,ite_mul,hm,schur]
  rw [← hid]
  exact ha.conjTranspose_mul_mul_same hinj

/-- For any parameter set, C¹ entries of a positive-definite matrix admit a
C¹ square Gram factor. The induction uses positive scalar Schur complements. -/
theorem cholesky (n : ℕ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (D : Set ℝ)
    (hc : ∀ i j, ContDiffOn ℝ 1 (fun t=>A t i j) D) (ha : ∀ t ∈ D, (A t).PosDef) :
    ∃ R : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, ContDiffOn ℝ 1 (fun t=>R t i j) D) ∧ ∀ t ∈ D, (R t).transpose * R t = A t := by
  induction n with
  | zero => exact ⟨fun _=>0, fun i=>Fin.elim0 i, fun _ _=>Subsingleton.elim _ _⟩
  | succ n ih =>
      let S (t : ℝ) := schur (A t)
      have hpos (t : ℝ) (ht : t∈D) := pivot_pos (A t) (ha t ht)
      have hcs (i j : Fin n) : ContDiffOn ℝ 1 (fun t=>S t i j) D := by
        unfold S schur
        exact (hc _ _).sub (((hc _ _).mul (hc _ _)).div (hc _ _) (fun t ht=>(hpos t ht).ne'))
      obtain ⟨R,hR,hgram⟩ := ih S hcs (fun t ht=> schur_pos (A t) (ha t ht))
      let root (t : ℝ) := Real.sqrt (A t 0 0)
      let U (t : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j => Fin.cases
        (Fin.cases (root t) (fun l=> A t 0 l.succ/root t) j)
        (fun k=> Fin.cases 0 (fun l => R t k l) j) i
      have hroot : ContDiffOn ℝ 1 root D := (hc _ _).sqrt (fun t ht=>(hpos t ht).ne')
      have hpR (t : ℝ) (ht : t ∈ D) : 0<root t := Real.sqrt_pos.mpr (hpos t ht)
      refine ⟨U,?_,?_⟩
      · intro i j
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact hroot
          | succ j => exact (hc _ _).div hroot (fun t ht=>(hpR t ht).ne')
        | succ i =>
          cases j using Fin.cases with
          | zero => exact contDiffOn_const
          | succ j => exact hR i j
      · intro t ht
        have hsq : (root t)^2 = A t 0 0 := Real.sq_sqrt (hpos t ht).le
        have hs (i j : Fin (n+1)) : A t i j = A t j i :=
          congrFun (congrFun (show (A t).transpose = A t by simpa using (ha t ht).1) j) i
        ext i j
        rw [Matrix.mul_apply,Fin.sum_univ_succ]
        simp only [Matrix.transpose_apply]
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => simpa [U,pow_two] using hsq
          | succ j => simp [U]; field_simp [(hpR t ht).ne']
        | succ i =>
          cases j using Fin.cases with
          | zero => simpa [U,(hpR t ht).ne'] using hs 0 i.succ
          | succ j =>
            have hg := congrFun (congrFun (hgram t ht) i) j
            change (∑ k, R t k i * R t k j) = _ at hg
            simp only [U, Fin.cases_zero, Fin.cases_succ,hg,S,schur]
            rw [← hsq, hs i.succ 0]
            field_simp [(hpR t ht).ne']
            ring


open scoped RealInnerProductSpace
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev M (a b : ℕ) := Matrix (Fin a) (Fin b) ℝ

def colPoint {d m : ℕ} (B : M d m) : Fin (m+1) → E d :=
  Fin.cases 0 (fun j => (WithLp.equiv 2 (Fin d → ℝ)).symm (fun k => B k j))

def entry {m : ℕ} (G : M m m) : Fin (m+1) → Fin (m+1) → ℝ :=
  Fin.cases (fun _ => 0) (fun i => Fin.cases 0 (fun j => G i j))

def sqEntry {m : ℕ} (G : M m m) (i j : Fin (m+1)) : ℝ :=
  entry G i i + entry G j j - 2 * entry G i j

private theorem inner_colPoint {d m : ℕ} (B : M d m) (i j : Fin (m+1)) :
    ⟪colPoint B i, colPoint B j⟫ = entry (B.transpose * B) i j := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [colPoint, entry]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [colPoint, entry]
    · simp [colPoint, entry, PiLp.inner_apply, Matrix.mul_apply, mul_comm]

private theorem sq_colPoint {d m : ℕ} (B : M d m) (i j : Fin (m+1)) :
    dist (colPoint B i) (colPoint B j)^2 = sqEntry (B.transpose * B) i j := by
  rw [dist_eq_norm, norm_sub_sq_real]
  simp only [sqEntry, ← real_inner_self_eq_norm_sq, inner_colPoint]
  ring

def differences {d m : ℕ} (p : Fin (m+1) → E d) : M d m :=
  fun k j => (p j.succ - p 0) k

private theorem centered_colPoint {d m : ℕ} (p : Fin (m+1) → E d) (i : Fin (m+1)) :
    colPoint (differences p) i = p i - p 0 := by
  refine Fin.cases ?_ (fun _ => ?_) i
  · simp [colPoint]
  · rfl

private theorem endpoint_entry {d m : ℕ} (p : Fin (m+1) → E d) (i j : Fin (m+1)) :
    sqEntry ((differences p).transpose * differences p) i j = dist (p i) (p j)^2 := by
  rw [← sq_colPoint, centered_colPoint, centered_colPoint, dist_sub_right]

private theorem entry_mix {m : ℕ} (A B : M m m) (u v : ℝ) (i j : Fin (m+1)) :
    entry (u • A + v • B) i j = u * entry A i j + v * entry B i j := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [entry]
  · refine Fin.cases ?_ (fun _ => ?_) j
    · simp [entry]
    · rfl

private theorem scale_psd {m : ℕ} (A : M m m) (hA : A.PosSemidef) (u : ℝ) (hu : 0 ≤ u) :
    (u • A).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · change (u • A).conjTranspose = u • A
    rw [Matrix.conjTranspose_smul, star_trivial, hA.1.eq]
  · rw [Matrix.smul_mulVec_assoc, dotProduct_smul]
    exact mul_nonneg hu (hA.2 x)

private theorem gram_psd {d m : ℕ} (B : M d m) : (B.transpose * B).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self B


/-- Adding the same diagonal matrix to both endpoint Grams keeps the
interior nonsingular, even when some of the original centers coincide. -/
def pencil {m : ℕ} (P Q : M m m) (ε t : ℝ) : M m m :=
  (1-t) • P + t • Q + Matrix.diagonal (fun _ => ε)

theorem pencil_pos {m : ℕ} {P Q : M m m} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (pencil P Q ε t).PosDef :=
  Matrix.PosDef.posSemidef_add
    ((scale_psd _ hP _ (sub_nonneg.mpr ht.2)).add (scale_psd _ hQ _ ht.1))
    (Matrix.PosDef.diagonal (fun _ => hε))

theorem sqEntry_add {m : ℕ} (P Q : M m m) (i j : Fin (m+1)) :
    sqEntry (P+Q) i j = sqEntry P i j + sqEntry Q i j := by
  have h (a b : Fin (m+1)) : entry (P+Q) a b = entry P a b + entry Q a b := by
    simpa using entry_mix P Q 1 1 a b
  simp only [sqEntry,h]
  ring

theorem smooth_regularization {d m : ℕ} (p q : Fin (m+1) → E d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ → M m m,
      (∀ i j, ContDiffOn ℝ 1 (fun t => R t i j) (Icc 0 1)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ((R t).transpose * R t).PosDef) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ i j,
      dist (colPoint (R t) i) (colPoint (R t) j)^2 =
        (1-t)*dist (p i) (p j)^2 + t*dist (q i) (q j)^2 +
          sqEntry (Matrix.diagonal (fun _ => ε)) i j := by
  let P := (differences p).transpose * differences p
  let Q := (differences q).transpose * differences q
  have pos (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := pencil_pos (gram_psd (differences p))
    (gram_psd (differences q)) hε ht
  have smooth (i j : Fin m) : ContDiffOn ℝ 1 (fun t => pencil P Q ε t i j) (Icc 0 1) := by
    change ContDiffOn ℝ 1 (fun t => (1-t)*(P i j) + t*(Q i j) + _) _
    fun_prop
  obtain ⟨R,hR,fac⟩ := cholesky m (pencil P Q ε) (Icc 0 1) smooth pos
  refine ⟨R,hR,fun t ht => (fac t ht) ▸ pos t ht,?_⟩
  intro t ht i j
  rw [sq_colPoint,fac t ht,pencil,sqEntry_add,← endpoint_entry p i j,← endpoint_entry q i j]
  dsimp only [P,Q,sqEntry]
  simp only [entry_mix]
  ring

#print axioms smooth_regularization
end RegularizedGram
