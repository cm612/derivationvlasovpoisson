module
public import RepulsiveChaos.Fast.Impact.MixedTrace

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos

/-- Scalar version of the centered weighted-pair estimate. -/
theorem weighted_pair_scalar {m : ℕ} (u : Fin m → ℝ) (q : Fin m → Fin m → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (hq : ∀ i j, 0 ≤ q i j)
    (hr : ∀ i, (∑ j, q i j) ≤ L) (hc : ∀ j, (∑ i, q i j) ≤ L) :
    (∑ i : Fin m, ∑ j : Fin m, ∑ _l : Fin m, q i j*(u i-u j)^2) ≤
      4*L*(∑ i, ∑ j ∈ Finset.Ioi i,(u i-u j)^2) := by
  classical
  by_cases hm : m=0
  · subst m; simp
  have hm' : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  let μ := (∑ i,u i)/(m:ℝ)
  let z (i : Fin m) := u i-μ
  have hcent : (∑ i, ∑ j ∈ Finset.Ioi i,(u i-u j)^2) = (m:ℝ)*∑ i,z i^2 := by
    have h := finiteDim_pair_variance u u
    simp only [← pow_two] at h
    rw [h]
    dsimp [z,μ]
    simp_rw [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul]
    field_simp
    rw [← Finset.mul_sum]
    ring
  have hpair : (∑ i, ∑ j,q i j*(u i-u j)^2) ≤ 4*L*(∑ i,z i^2) := by
    calc
      _ ≤ ∑ i, ∑ j,q i j*(2*z i^2+2*z j^2) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (hq i j)
        dsimp [z]
        nlinarith [sq_nonneg (u i+u j-2*μ)]
      _ = 2*(∑ i,(∑ j,q i j)*z i^2)+2*(∑ j,(∑ i,q i j)*z j^2) := by
        have he (i j : Fin m) : q i j*(2*z i^2+2*z j^2)=2*(q i j*z i^2)+2*(q i j*z j^2) := by ring
        simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum]
        congr 1
        · congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul]
        · congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
      _ ≤ 2*(∑ i,L*z i^2)+2*(∑ j,L*z j^2) :=
        add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)) (by norm_num))
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)) (by norm_num))
      _ = _ := by rw [← Finset.mul_sum]; ring
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  rw [hcent]
  calc
    _ ≤ (m:ℝ)*(4*L*∑ i,z i^2) := mul_le_mul_of_nonneg_left hpair hm'.le
    _ = _ := by ring

theorem weighted_antisymm_scalar {m : ℕ} (y : Fin m → Fin m → ℝ) (q : Fin m → Fin m → ℝ)
    (L : ℝ) (hy : ∀ i,y i i=0) (hys : ∀ i j,y j i = -y i j) (hr : ∀ i,(∑ j,q i j)≤ L) :
    (∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,q i j*(y i l)^2) ≤
      2*L*(∑ i : Fin m, ∑ l ∈ Finset.Ioi i,(y i l)^2) := by
  have he := finiteDim_pair_double (fun i j => (y i j)^2)
    (fun i j => by rw [hys i j]; ring) (fun i => by simp [hy])
  calc
    _ = ∑ i, ∑ l,(∑ j,q i j)*(y i l)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ ∑ i, ∑ l,L*(y i l)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro l _
      exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
    _ = _ := by simp_rw [← Finset.mul_sum]; rw [← he]; ring

noncomputable def fastQForm (x : Pos) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i, ∑ j, x i*A i j*x j

theorem fastQForm_sub (x : Pos) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    fastQForm x (A-B) = fastQForm x A-fastQForm x B := by
  simp [fastQForm,Matrix.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]

theorem fastQForm_smul (x : Pos) (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    fastQForm x (c • A) = c*fastQForm x A := by
  simp only [fastQForm,Matrix.smul_apply,smul_eq_mul]
  simp_rw [show ∀ a b d : ℝ, a*(c*b)*d=c*(a*b*d) from fun _ _ _ => by ring,← Finset.mul_sum]

theorem fastQForm_sum {ι : Type*} (x : Pos) (s : Finset ι) (A : ι → Matrix (Fin 3) (Fin 3) ℝ) :
    fastQForm x (∑ k ∈ s,A k) = ∑ k ∈ s,fastQForm x (A k) := by
  simp only [fastQForm,Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s:=s)]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]

theorem fastQForm_outer (x y : Pos) : fastQForm x (outerMatrix y) = (inner ℝ x y)^2 := by
  rw [PiLp.inner_apply]
  simp only [fastQForm,outerMatrix,Real.inner_apply,pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- P5.2: exact weighted-tensor Loewner comparisons, including the empty set. -/
theorem weighted_tensor_loewner {m : ℕ} (V : Fin m → Pos) (y : Fin m → Fin m → Pos)
    (qij : Fin m → Fin m → ℝ) (L : ℝ) (hL : 0 ≤ L) (hy : ∀ i, y i i = 0)
    (hys : ∀ i j, y j i = -y i j) (hq : ∀ i j, 0 ≤ qij i j) (hr : ∀ i, (∑ j, qij i j) ≤ L)
    (hc : ∀ j, (∑ i, qij i j) ≤ L) :
    (((4 * L) • (∑ i : Fin m, ∑ j ∈ Finset.Ioi i, outerMatrix (V i - V j))) -
        ∑ i : Fin m, ∑ j : Fin m, ∑ _l : Fin m, qij i j • outerMatrix (V i - V j)).PosSemidef ∧
    (((2 * L) • (∑ i : Fin m, ∑ l ∈ Finset.Ioi i, outerMatrix (y i l))) -
        ∑ i : Fin m, ∑ _j : Fin m, ∑ l : Fin m, qij i _j • outerMatrix (y i l)).PosSemidef := by
  constructor <;> apply finiteDim_posSemidef
  · constructor
    · intro k l
      simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.sum_apply,outerMatrix,smul_eq_mul]
      simp only [mul_comm ((V _ - V _) k)]
    · intro x
      change 0 ≤ fastQForm x _
      simp_rw [fastQForm_sub,fastQForm_smul,fastQForm_sum,fastQForm_smul,fastQForm_outer,inner_sub_right]
      exact sub_nonneg.mpr (weighted_pair_scalar (fun i => inner ℝ x (V i)) qij L hL hq hr hc)
  · constructor
    · intro k l
      simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.sum_apply,outerMatrix,smul_eq_mul]
      simp only [mul_comm]
    · intro x
      change 0 ≤ fastQForm x _
      simp_rw [fastQForm_sub,fastQForm_smul,fastQForm_sum,fastQForm_smul,fastQForm_outer]
      exact sub_nonneg.mpr (weighted_antisymm_scalar (fun i j => inner ℝ x (y i j)) qij L
        (fun i => by rw [hy i,inner_zero_right]) (fun i j => by rw [hys i j,inner_neg_right]) hr)

end RepulsiveChaos
