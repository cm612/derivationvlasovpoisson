module
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Matrix
open scoped ENNReal
namespace ChaosF.Proofs

/-- Determinant of columnwise integrals, with independent column variables. -/
theorem det_column_integrals {n : ℕ} (μ : Fin n→Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : Fin n→Fin n→ℝ→ℝ) (hf : ∀ j l,Integrable (f j l) (μ l)) :
    (Matrix.of fun j l=>∫ x,f j l x ∂μ l).det =
      ∫ x : Fin n→ℝ,(Matrix.of fun j l=>f j l (x l)).det ∂Measure.pi μ := by
  classical
  simp only [Matrix.det_apply',Matrix.of_apply]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro σ hσ
    rw [integral_const_mul,integral_fintype_prod_eq_prod]
  · intro σ hσ
    exact (Integrable.fintype_prod fun i=>hf (σ i) i).const_mul _

theorem det_column_integrable {n : ℕ} (μ : Fin n→Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : Fin n→Fin n→ℝ→ℝ) (hf : ∀ j l,Integrable (f j l) (μ l)) :
    Integrable (fun x : Fin n→ℝ=>(Matrix.of fun j l=>f j l (x l)).det) (Measure.pi μ) := by
  classical
  simp only [Matrix.det_apply',Matrix.of_apply]
  exact integrable_finsetSum _ fun σ _=>(Integrable.fintype_prod fun i=>hf (σ i) i).const_mul _

/-- Upper bidiagonal change of columns: keep column 0, replace column l+1 by its
difference with column l, simultaneously. -/
def diffColumns (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of (fun i=>Fin.cases (if i=0 then 1 else 0)
    (fun j=> (if i=j.succ then 1 else 0)-(if i=j.castSucc then 1 else 0)))

theorem diffColumns_det (n : ℕ) : (diffColumns n).det=1 := by
  classical
  rw [Matrix.det_of_isUpperTriangular]
  · apply Finset.prod_eq_one
    intro i _
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [diffColumns]
    · simp [diffColumns,show j.succ≠j.castSucc by intro h; have := congrArg Fin.val h; simp at this]
  · intro i j hji
    change j < i at hji
    revert hji
    refine Fin.cases ?_ (fun j' hji=>?_) j
    · intro hji; simp [diffColumns,ne_of_gt hji]
    · have hne : i≠j'.succ := ne_of_gt hji
      have hne' : i≠j'.castSucc := ne_of_gt (Fin.castSucc_lt_succ.trans hji)
      simp [diffColumns,hne,hne']

theorem mul_diffColumns_zero {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i : Fin (n+1)) :
    (A*diffColumns n) i 0=A i 0 := by
  classical
  simp [Matrix.mul_apply,diffColumns,mul_ite]

theorem mul_diffColumns_succ {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i : Fin (n+1)) (j : Fin n) :
    (A*diffColumns n) i j.succ=A i j.succ-A i j.castSucc := by
  classical
  simp [Matrix.mul_apply,diffColumns,mul_sub,mul_ite,Finset.sum_sub_distrib]

/-- Positivity for exponential matrices, arbitrary real exponents and nodes.
Induction normalizes the first row, takes adjacent column differences, then uses
FTC and the determinant-of-integrals identity on ordered disjoint intervals. -/
theorem exp_vandermonde_pos {n : ℕ} (x s : Fin n→ℝ) (hx : StrictMono x) (hs : StrictMono s) :
    0<(Matrix.of fun j l=>Real.exp (s j*x l)).det := by
  induction n with
  | zero => simp
  | succ n ih =>
    classical
    let d (j : Fin n) := s j.succ-s 0
    have hd (j : Fin n) : 0<d j := sub_pos.mpr (hs (Fin.succ_pos j))
    have hds : StrictMono d := fun i j hij=>sub_lt_sub_right (hs (Fin.succ_lt_succ_iff.mpr hij)) _
    let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of (fun j l=>Real.exp ((s j-s 0)*x l))
    let B := A*diffColumns n
    have hA : (Matrix.of fun j l=>Real.exp (s j*x l)).det =
        (∏ l,Real.exp (s 0*x l))*A.det := by
      rw [←Matrix.det_mul_row]
      congr 1
      ext i j
      simp [A,←Real.exp_add]
      congr 1
      ring
    have hB : B.det=A.det := by simp [B,Matrix.det_mul,diffColumns_det]
    have hB0 : B 0 0=1 := by rw [show B=A*diffColumns n from rfl,mul_diffColumns_zero];simp [A]
    have hBs (j : Fin n) : B 0 j.succ=0 := by rw [show B=A*diffColumns n from rfl,mul_diffColumns_succ];simp [A]
    have hminor : B.det=(B.submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
      simp [hB0,hBs,Fin.zero_succAbove]
    let μ (l : Fin n) := volume.restrict (Ioo (x l.castSucc) (x l.succ))
    have hends (l : Fin n) : x l.castSucc<x l.succ := hx Fin.castSucc_lt_succ
    have hInt (j l : Fin n) : Integrable (fun t=>Real.exp (d j*t)) (μ l) := by
      apply Integrable.mono_measure (ν:=volume.restrict (Icc (x l.castSucc) (x l.succ)))
      · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
      · exact Measure.restrict_mono Ioo_subset_Icc_self le_rfl
    have hFTC (j l : Fin n) : B j.succ l.succ =
        d j * (∫ t,Real.exp (d j*t) ∂μ l) := by
      rw [show B=A*diffColumns n from rfl,mul_diffColumns_succ]
      change Real.exp (d j*x l.succ)-Real.exp (d j*x l.castSucc)=_
      have hder (t : ℝ) : HasDerivAt (fun t=>Real.exp (d j*t)) (d j*Real.exp (d j*t)) t := by
        simpa only [Function.comp_def,mul_one,mul_comm (Real.exp (d j*t))] using ((Real.hasDerivAt_exp (d j*t)).comp t ((hasDerivAt_id t).const_mul (d j)))
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=x l.castSucc) (b:=x l.succ) (f:=fun t=>Real.exp (d j*t))
        (fun t _=>hder t) ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
      rw [←he,intervalIntegral.integral_of_le (hends l).le,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      rw [integral_const_mul]
    have hm : (B.submatrix Fin.succ Fin.succ).det=
        (∏ j,d j)*(Matrix.of fun j l=>∫ t,Real.exp (d j*t) ∂μ l).det := by
      rw [←Matrix.det_mul_column]
      congr 1;ext j l;exact hFTC j l
    have hD : 0<(Matrix.of fun j l=>∫ t,Real.exp (d j*t) ∂μ l).det := by
      rw [det_column_integrals μ _ hInt]
      let U := Set.pi Set.univ (fun l : Fin n=>Ioo (x l.castSucc) (x l.succ))
      have hU : ∀ᵐ z : Fin n→ℝ ∂Measure.pi μ,z∈U := by
        have hall (l : Fin n) : ∀ᵐ z : Fin n→ℝ ∂Measure.pi μ,z l∈Ioo (x l.castSucc) (x l.succ) :=
          (Measure.tendsto_eval_ae_ae (μ:=μ) (i:=l)).eventually (ae_restrict_mem measurableSet_Ioo)
        exact (ae_all_iff.mpr hall).mono fun z hz l _=>hz l
      have hpos : ∀ᵐ z : Fin n→ℝ ∂Measure.pi μ,0<(Matrix.of fun j l=>Real.exp (d j*z l)).det := by
        filter_upwards [hU] with z hz
        apply ih z d _ hds
        intro i j hij
        have hi := hz i (mem_univ i)
        have hj := hz j (mem_univ j)
        exact hi.2.trans_le ((hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans hj.1.le)
      have hμ : Measure.pi μ ≠ 0 := by
        intro he
        have hz : (Measure.pi μ) Set.univ = 0 := by rw [he];simp
        rw [Measure.pi_univ] at hz
        have hp : ∀ l, μ l Set.univ≠0 := by
          intro l
          simpa [μ,Real.volume_Ioo] using hends l
        exact (Finset.prod_ne_zero_iff.mpr fun l _=>hp l) hz
      rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h=>h.le) (det_column_integrable μ _ hInt)]
      by_contra! h
      have hz : ∀ᵐ z : Fin n→ℝ ∂Measure.pi μ,(Matrix.of fun j l=>Real.exp (d j*z l)).det=0 := by
        rw [ae_iff]
        exact le_antisymm h bot_le
      have he : ∀ᵐ _ : Fin n→ℝ ∂Measure.pi μ,False := by filter_upwards [hz,hpos] with z hz hp;linarith
      exact hμ (by simpa using he)
    rw [hA,←hB,hminor,hm]
    exact mul_pos (Finset.prod_pos fun _ _=>Real.exp_pos _) (mul_pos (Finset.prod_pos fun j _=>hd j) hD)

theorem generalized_vandermonde_pos_proof {n : ℕ} (u s : Fin n → ℝ) (hu0 : ∀ l, 0 < u l) (hu : StrictMono u)
    (hs0 : ∀ j, 0 < s j) (hs : StrictMono s) :
    0 < (Matrix.of fun (j l : Fin n) => (u l) ^ (s j)).det := by
  have he : (Matrix.of fun (j l : Fin n)=> (u l)^(s j))=
      Matrix.of (fun (j l : Fin n)=>Real.exp (s j*Real.log (u l))) := by
    ext j l
    simp [Real.rpow_def_of_pos (hu0 l),mul_comm]
  rw [he]
  exact exp_vandermonde_pos (fun l=>Real.log (u l)) s (fun i j hij=>Real.log_lt_log (hu0 i) (hu hij)) hs

theorem moment_matrix_det_pos_proof {n : ℕ} (ψ : Fin n → ℝ → ℝ) (a b s : Fin n → ℝ)
    (hψc : ∀ l, Continuous (ψ l)) (hψ0 : ∀ l u, 0 ≤ ψ l u)
    (hψne : ∀ l, ∃ u, ψ l u ≠ 0) (hsupp : ∀ l u, ψ l u ≠ 0 → a l < u ∧ u < b l)
    (ha0 : ∀ l, 0 < a l) (hab : ∀ l, a l < b l) (hb : ∀ l l' : Fin n, l < l' → b l ≤ a l')
    (hs0 : ∀ j, 0 < s j) (hs : StrictMono s) :
    0 < (Matrix.of fun (j l : Fin n) => ∫ u, u ^ (s j) * ψ l u).det := by
  classical
  let f (j l : Fin n) (x : ℝ) := x^(s j)*ψ l x
  have hfc (j l : Fin n) : Continuous (f j l) :=
    (Real.continuous_rpow_const (hs0 j).le).mul (hψc l)
  have hfi (j l : Fin n) : Integrable (f j l) volume := by
    apply (hfc j l).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    intro x hx
    have hx' : ψ l x≠0 := fun h=>hx (by simp [f,h])
    exact ⟨(hsupp l x hx').1.le,(hsupp l x hx').2.le⟩
  change 0 < (Matrix.of fun j l=>∫ u,f j l u).det
  rw [det_column_integrals (fun _=>volume) f hfi]
  let G (x : Fin n→ℝ) := (Matrix.of fun j l=>f j l (x l)).det
  have hGcont : Continuous G := by
    apply Continuous.matrix_det
    exact continuous_matrix fun j l=>(hfc j l).comp (continuous_apply l)
  have hGintegrable : Integrable G (Measure.pi (fun _ : Fin n=>volume)) :=
    det_column_integrable (fun _=>volume) f hfi
  have hGpos (x : Fin n→ℝ) (hx : ∀ l,ψ l (x l)≠0) : 0<G x := by
    have hEq : G x=(∏ l,ψ l (x l))*(Matrix.of fun j l=>(x l)^(s j)).det := by
      unfold G
      rw [←Matrix.det_mul_row]
      congr 1;ext j l;simp [f,mul_comm]
    have hx0 (l : Fin n) : 0<x l := (ha0 l).trans (hsupp l _ (hx l)).1
    have hxs : StrictMono x := fun i j hij=>
      (hsupp i _ (hx i)).2.trans_le ((hb i j hij).trans (hsupp j _ (hx j)).1.le)
    rw [hEq]
    exact mul_pos (Finset.prod_pos fun l _=>lt_of_le_of_ne (hψ0 l _) (Ne.symm (hx l)))
      (generalized_vandermonde_pos_proof x s hx0 hxs hs0 hs)
  have hG0 : 0≤G := by
    intro x
    by_cases hx : ∀ l,ψ l (x l)≠0
    · exact (hGpos x hx).le
    · push_neg at hx
      obtain ⟨l,hl⟩ := hx
      have hzero : G x=0 := Matrix.det_eq_zero_of_column_eq_zero l (fun j=>by simp [f,hl])
      simp [hzero]
  choose x hx using hψne
  exact integral_pos_of_integrable_nonneg_ne_zero hGcont hGintegrable hG0 (hGpos x hx).ne'

end ChaosF.Proofs
