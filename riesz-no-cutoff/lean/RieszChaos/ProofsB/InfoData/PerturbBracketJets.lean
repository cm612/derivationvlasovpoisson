module
public import RieszChaos.ProofsB.InfoData.PerturbBracketHessian
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
namespace RieszChaos.ProofsB
open Set Finset
open scoped ContDiff RealInnerProductSpace

/-- All positive order derivatives of the Euclidean Japanese bracket
are bounded. Normalize its quadratic argument to one at the point,
so the square-root jets are evaluated away from zero. -/
theorem w1_euclidean_bracket_jets {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (n : ℕ) :
    ∃ A : ℝ,0<A ∧ ∀ j : ℕ,1≤j→j≤n→∀ x : V,
      ‖iteratedFDeriv ℝ j (fun z : V=>Real.sqrt (1+‖z‖^2)) x‖≤A := by
  let B := 1+∑ j∈range (n+1),‖iteratedFDerivWithin ℝ j Real.sqrt (Ioi 0) 1‖
  let A := (n.factorial:ℝ)*B*2^n
  have hB : 0<B := by unfold B; positivity
  have hnfac : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  refine ⟨A,by unfold A; positivity,?_⟩
  intro j hj hjn x
  let q := fun z : V=>1+‖z‖^2
  let J := Real.sqrt (q x)
  have hJ : 1≤J := (Real.le_sqrt (by norm_num) (by unfold q; positivity)).2 (by unfold q; nlinarith [sq_nonneg ‖x‖])
  have hJ0 : 0<J := zero_lt_one.trans_le hJ
  have hJ2 : J^2=q x := Real.sq_sqrt (by unfold q; positivity)
  have hxJ : ‖x‖≤J := (Real.le_sqrt (norm_nonneg _) (by unfold q; positivity)).2 (by unfold q; nlinarith [sq_nonneg ‖x‖])
  have hq : ContDiff ℝ (⊤:ℕ∞) q := contDiff_const.add (contDiff_norm_sq ℝ)
  let L : V→L[ℝ] (V→L[ℝ] ℝ) := 2 • innerSL ℝ
  have hL : ‖L‖≤2 := by
    unfold L
    exact (norm_nsmul_le (n:=2) (a:=(innerSL ℝ : V→L[ℝ] V→L[ℝ] ℝ))).trans
      (by simpa using mul_le_mul_of_nonneg_left (norm_innerSL_le ℝ (E:=V)) (show (0:ℝ)≤2 by norm_num))
  have hqd : fderiv ℝ q=L := by
    funext y
    exact (((hasFDerivAt_id (𝕜:=ℝ) y).norm_sq).const_add 1).fderiv
  have hq1 : ‖iteratedFDeriv ℝ 1 q x‖≤2*J := by
    rw [norm_iteratedFDeriv_one,hqd]
    exact (L.le_opNorm x).trans (mul_le_mul hL hxJ (norm_nonneg _) (by norm_num))
  have hq2 : ‖iteratedFDeriv ℝ 2 q x‖≤2 := by
    rw [←norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one,hqd,L.fderiv]
    exact hL
  have hqz (i : ℕ) (hi : 3 ≤ i) : iteratedFDeriv ℝ i q x=0 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    apply norm_eq_zero.mp
    rw [hk,←norm_iteratedFDeriv_fderiv,hqd]
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    rw [ha,←norm_iteratedFDeriv_fderiv]
    have he : fderiv ℝ L=fun _=>L := funext fun _=>L.fderiv
    rw [he,iteratedFDeriv_const_of_ne (by omega : a≠0)]
    simp
  let F : V→ℝ := (J^2)⁻¹ • q
  have hF : ContDiff ℝ n F := (hq.of_le (show (n:ℕ∞ω)≤↑(⊤:ℕ∞) by simp)).const_smul ((J^2)⁻¹)
  have hFx : F x=1 := by
    change (J^2)⁻¹*q x=1
    rw [←hJ2,inv_mul_cancel₀ (pow_ne_zero _ hJ0.ne')]
  have hFp (y : V) : 0<F y := by
    change 0<(J^2)⁻¹*q y
    exact mul_pos (inv_pos.mpr (pow_pos hJ0 _)) (by unfold q; positivity)
  have hFb (i : ℕ) (hi : 1 ≤ i) (_hij : i ≤ j) : ‖iteratedFDeriv ℝ i F x‖≤(2/J)^i := by
    unfold F
    rw [iteratedFDeriv_const_smul_apply ((hq.of_le (show (i:ℕ∞ω)≤↑(⊤:ℕ∞) by simp)).contDiffAt),norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos hJ0 _))]
    rcases eq_or_lt_of_le hi with rfl|hi'
    · exact (mul_le_mul_of_nonneg_left hq1 (by positivity)).trans_eq (by field_simp)
    · by_cases h : i=2
      · subst i
        refine (mul_le_mul_of_nonneg_left hq2 (by positivity)).trans ?_
        rw [show (2/J)^2=4*(J^2)⁻¹ by field_simp <;> norm_num]
        nlinarith [inv_pos.mpr (pow_pos hJ0 2)]
      · rw [hqz i (by omega),norm_zero,mul_zero]; positivity
  have hs : ContDiffOn ℝ n Real.sqrt (Ioi 0) := contDiffOn_id.sqrt (fun y hy=>ne_of_gt hy)
  have hC (i : ℕ) (hi : i≤j) : ‖iteratedFDerivWithin ℝ i Real.sqrt (Ioi 0) (F x)‖≤B := by
    rw [hFx]
    have h := single_le_sum (f:=fun j=>‖iteratedFDerivWithin ℝ j Real.sqrt (Ioi 0) 1‖)
      (fun _ _=>norm_nonneg _) (mem_range.mpr (by omega : i<n+1))
    unfold B
    linarith
  have hcomp := norm_iteratedFDeriv_comp_le' (t:=Ioi 0)
    (by rintro y ⟨z,rfl⟩; exact hFp z) isOpen_Ioi.uniqueDiffOn hs hF (by exact_mod_cast hjn) x hC hFb
  have he : (fun z : V=>Real.sqrt (1+‖z‖^2))=J • (Real.sqrt ∘ F) := by
    funext z
    change Real.sqrt (q z)=J*Real.sqrt ((J^2)⁻¹*q z)
    rw [Real.sqrt_mul (by positivity),Real.sqrt_inv,Real.sqrt_sq hJ0.le]
    field_simp
  rw [he]
  have hc : ContDiffAt ℝ j (Real.sqrt ∘ F) x :=
    ((hs (F x) (hFp x)).contDiffAt (isOpen_Ioi.mem_nhds (hFp x))).comp x hF.contDiffAt
      |>.of_le (by exact_mod_cast hjn)
  rw [iteratedFDeriv_const_smul_apply hc,norm_smul,Real.norm_eq_abs,abs_of_pos hJ0]
  refine (mul_le_mul_of_nonneg_left hcomp hJ0.le).trans ?_
  have hfac : (j.factorial:ℝ)≤n.factorial := by exact_mod_cast Nat.factorial_le hjn
  have hpow : (2:ℝ)^j≤2^n := pow_le_pow_right₀ (by norm_num) hjn
  have hJp : J≤J^j := le_self_pow₀ hJ (by omega)
  calc
    _ = (j.factorial:ℝ)*B*2^j*(J/J^j) := by rw [div_pow]; ring
    _ ≤ (j.factorial:ℝ)*B*2^j*1 := by
      exact mul_le_mul_of_nonneg_left ((div_le_one (pow_pos hJ0 j)).mpr hJp) (by positivity)
    _ ≤ A := by unfold A; rw [mul_one]; gcongr

/-- All positive phase derivatives of the actual six-dimensional
bracket, in the product norm. -/
theorem w1_bracket_positive_jets (n : ℕ) :
    ∃ A : ℝ,0<A ∧ ∀ j : ℕ,1≤j→j≤n→∀ z : Phase,
      ‖iteratedFDeriv ℝ j japaneseBracket z‖≤A := by
  obtain ⟨A,hA,hb⟩ := w1_euclidean_bracket_jets (V:=WNormE) n
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ Pos Pos).symm
  let R := max 1 ‖e.toContinuousLinearMap‖
  have hR : 1≤R := le_max_left _ _
  refine ⟨A*R^n,by positivity,?_⟩
  intro j hj hjn z
  let q := fun x : WNormE=>Real.sqrt (1+‖x‖^2)
  have he : japaneseBracket = q ∘ e.toContinuousLinearMap := by
    funext z
    change Real.sqrt (1+phaseNormSq z)=Real.sqrt (1+‖e z‖^2)
    rw [←phaseNormSq_ofLp (e z)]
    rfl
  rw [he]
  have hq : ContDiff ℝ j q := (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun x=>by positivity)
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hq z le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact (mul_le_mul (hb j hj hjn _) (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) j) (by positivity) hA.le).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hjn) hA.le)

end RieszChaos.ProofsB
