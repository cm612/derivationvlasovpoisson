module

public import RieszChaos.ProofsB.SignCore.Sgq3A

/-! # Q3 block inverse (prefix `sgq3b_`): classes of the inverse of a `κ`-indexed block,
and the one-block Schur identity. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ} {β : P → ℝ}

theorem sgq3b_det_cd {V : Set (ι × κ → ℝ)} {M : (ι × κ → ℝ) → Matrix κ κ ℝ}
    (hM : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => M x a b) V) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (M x).det) V := by
  simp only [Matrix.det_apply]
  refine ContDiffOn.sum (fun σ _ => ?_)
  simp only [Units.smul_def, zsmul_eq_mul]
  refine contDiffOn_const.mul ?_
  have h := contDiffOn_prod' (𝕜 := ℝ) (t := (Finset.univ : Finset κ)) (s := V)
    (f := fun i x => M x (σ i) i) (fun i _ => hM (σ i) i)
  exact h.congr (fun x _ => by simp [Finset.prod_apply])

theorem sgq3b_adj_cd {V : Set (ι × κ → ℝ)} {M : (ι × κ → ℝ) → Matrix κ κ ℝ}
    (hM : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => M x a b) V) (a b : κ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (M x).adjugate a b) V := by
  simp only [Matrix.adjugate_apply]
  refine sgq3b_det_cd (fun a' b' => ?_)
  by_cases h : a' = b
  · simp only [Matrix.updateRow_apply, ite_eq_left_iff, h]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_apply, h, ite_false]
    exact hM a' b'

theorem sgq3b_inv_cd {V : Set (ι × κ → ℝ)} {M : (ι × κ → ℝ) → Matrix κ κ ℝ}
    (hM : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => M x a b) V)
    (hdet : ∀ x ∈ V, (M x).det ≠ 0) (a b : κ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (M x)⁻¹ a b) V := by
  have e : (fun x => (M x)⁻¹ a b) = fun x => ((M x).det)⁻¹ * (M x).adjugate a b := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [e]
  exact ((sgq3b_det_cd hM).inv hdet).mul (sgq3b_adj_cd hM a b)

theorem sgq3b_sum (hU : ∀ p, IsOpen (U p)) {b : P → ℝ} {m : ℕ} {E : Finset ι}
    {γ : Type*} [DecidableEq γ] (s : Finset γ) {f : γ → P → (ι × κ → ℝ) → ℝ}
    (h : ∀ k ∈ s, SgqCl U W b m E (f k)) :
    SgqCl U W b m E (fun p x => ∑ k ∈ s, f k p x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact sgq3a_zero hU
  | @insert a s ha ih =>
    have e : (fun p x => ∑ k ∈ insert a s, f k p x)
        = fun p x => f a p x + ∑ k ∈ s, f k p x := by
      funext p x
      rw [Finset.sum_insert ha]
    rw [e]
    exact sgq0_add hU (h a (Finset.mem_insert_self _ _))
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem sgq3b_pd_sum {x : ι × κ → ℝ} (c : ι × κ) {γ : Type*} [DecidableEq γ] (s : Finset γ)
    (f : γ → (ι × κ → ℝ) → ℝ) (hf : ∀ m ∈ s, DifferentiableAt ℝ (f m) x) :
    sgqPd c (fun y => ∑ m ∈ s, f m y) x = ∑ m ∈ s, sgqPd c (f m) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgqPd]
  | @insert a s ha ih =>
    have hd : DifferentiableAt ℝ (fun y => ∑ m ∈ s, f m y) x := by
      have h0 := DifferentiableAt.sum (u := s) (A := f) (x := x)
        (fun m hm => hf m (Finset.mem_insert_of_mem hm))
      rw [Finset.sum_fn] at h0
      exact h0
    have e : (fun y => ∑ m ∈ insert a s, f m y) = fun y => f a y + ∑ m ∈ s, f m y := by
      funext y
      rw [Finset.sum_insert ha]
    rw [e]
    refine (sgq0_pd_add c (hf a (Finset.mem_insert_self _ _)) hd).trans ?_
    rw [ih (fun m hm => hf m (Finset.mem_insert_of_mem hm)), Finset.sum_insert ha]

/-- Derivative of an entry of an inverse of a `κ`-indexed matrix family. -/
theorem sgq3b_deriv {V : Set (ι × κ → ℝ)} (hV : IsOpen V)
    {M : (ι × κ → ℝ) → Matrix κ κ ℝ}
    (hM : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => M x a b) V)
    (hdet : ∀ x ∈ V, (M x).det ≠ 0) {x : ι × κ → ℝ} (hx : x ∈ V) (c : ι × κ) (a b : κ) :
    sgqPd c (fun y => (M y)⁻¹ a b) x =
      -∑ a1, ∑ b1, (M x)⁻¹ a a1 * sgqPd c (fun y => M y a1 b1) x * (M x)⁻¹ b1 b := by
  have hdA : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x :=
    fun a b => sgq0_diff hV (hM a b) hx
  have hdB : ∀ a b, DifferentiableAt ℝ (fun y => (M y)⁻¹ a b) x :=
    fun a b => sgq0_diff hV (sgq3b_inv_cd hM hdet a b) hx
  have hid : ∀ y ∈ V, ∀ k l, ∑ m, M y k m * (M y)⁻¹ m l = (1 : Matrix κ κ ℝ) k l :=
    fun y hy k l => by
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet y hy))]
  have hBA : ∀ i k, ∑ m, (M x)⁻¹ i m * M x m k = (1 : Matrix κ κ ℝ) i k :=
    fun i k => by
      rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hdet x hx))]
  have hE : ∀ k l, ∑ m, (sgqPd c (fun y => M y k m) x * (M x)⁻¹ m l
      + M x k m * sgqPd c (fun y => (M y)⁻¹ m l) x) = 0 := by
    intro k l
    have hc := sgq0_pd_congr hV (g' := fun _ => (1 : Matrix κ κ ℝ) k l)
      (fun y hy => hid y hy k l) hx c
    rw [sgq3b_pd_sum c _ (fun m y => M y k m * (M y)⁻¹ m l)
      (fun m _ => DifferentiableAt.mul (hdA k m) (hdB m l))] at hc
    have hterm : ∀ m, sgqPd c (fun y => M y k m * (M y)⁻¹ m l) x
        = sgqPd c (fun y => M y k m) x * (M x)⁻¹ m l
          + M x k m * sgqPd c (fun y => (M y)⁻¹ m l) x :=
      fun m => sgq0_pd_mul c (hdA k m) (hdB m l)
    rw [Finset.sum_congr rfl (fun m _ => hterm m)] at hc
    have hz : sgqPd c (fun _ => (1 : Matrix κ κ ℝ) k l) x = 0 := by
      simp [sgqPd]
    rw [hz] at hc
    exact hc
  have hsplit : ∀ m j, ∑ k, M x m k * sgqPd c (fun y => (M y)⁻¹ k j) x
      = -∑ k, sgqPd c (fun y => M y m k) x * (M x)⁻¹ k j := by
    intro m j
    have h := hE m j
    rw [Finset.sum_add_distrib] at h
    linarith
  calc sgqPd c (fun y => (M y)⁻¹ a b) x
      = ∑ k, (1 : Matrix κ κ ℝ) a k * sgqPd c (fun y => (M y)⁻¹ k b) x := by
        simp [Matrix.one_apply]
    _ = ∑ k, (∑ m, (M x)⁻¹ a m * M x m k) * sgqPd c (fun y => (M y)⁻¹ k b) x := by
        simp only [hBA]
    _ = ∑ m, (M x)⁻¹ a m * ∑ k, M x m k * sgqPd c (fun y => (M y)⁻¹ k b) x := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
    _ = ∑ m, (M x)⁻¹ a m * (-∑ k, sgqPd c (fun y => M y m k) x * (M x)⁻¹ k b) := by
        simp only [hsplit]
    _ = -∑ a1, ∑ b1, (M x)⁻¹ a a1 * sgqPd c (fun y => M y a1 b1) x * (M x)⁻¹ b1 b := by
        simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, mul_assoc]

/-- Order-zero part of the entries of the inverse of a block. -/
theorem sgq3b_lvl0 (w : SgqWeight U W) {f : ι} {M : P → (ι × κ → ℝ) → Matrix κ κ ℝ}
    (hent0 : ∀ a b, SgqCl U W (fun _ => 1) 0 {f} (fun p x => M p x a b))
    (hdet : ∀ p, ∀ x ∈ U p, IsUnit (M p x).det) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ p, ∀ x ∈ U p, ∀ a b, |(M p x)⁻¹ a b| ≤ C) (a b : κ) :
    (∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (M p x)⁻¹ a b) (U p)) ∧
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ p, ∀ x ∈ U p,
        |(M p x)⁻¹ a b| ≤ C' * (fun _ : P => (1 : ℝ)) p * W p {f} x := by
  refine ⟨fun p => sgq3b_inv_cd (M := M p) (fun a' b' => (hent0 a' b').1 p)
    (fun x hx => isUnit_iff_ne_zero.1 (hdet p x hx)) a b, C, hC0, fun p x hx => ?_⟩
  show |(M p x)⁻¹ a b| ≤ C * 1 * W p {f} x
  rw [w.one p f x hx]
  simp only [mul_one]
  exact hC p x hx a b

/-- Classes of the inverse of a block family, up to level `K`. -/
theorem sgq3b_blk (w : SgqWeight U W) {f : ι} {K : ℕ} {M : P → (ι × κ → ℝ) → Matrix κ κ ℝ}
    (hent : ∀ m ≤ K, ∀ a b, SgqCl U W (fun _ => 1) m {f} (fun p x => M p x a b))
    (hdet : ∀ p, ∀ x ∈ U p, IsUnit (M p x).det)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ p, ∀ x ∈ U p, ∀ a b, |(M p x)⁻¹ a b| ≤ C) :
    ∀ m ≤ K, ∀ a b, SgqCl U W (fun _ => 1) m {f} (fun p x => (M p x)⁻¹ a b) := by
  have hU := w.isOpen
  intro m
  induction m with
  | zero =>
    intro _ a b
    exact sgq3b_lvl0 w (fun a' b' => hent 0 (Nat.zero_le _) a' b') hdet hC0 hC a b
  | succ m ih =>
    intro hm a b
    have hm' : m ≤ K := by omega
    refine ⟨sgq3b_lvl0 w (fun a' b' => hent 0 (Nat.zero_le _) a' b') hdet hC0 hC a b,
      fun c => ?_⟩
    have hT : ∀ a1 b1, SgqCl U W (fun _ => 1) m (insert c.1 {f})
        (fun p x => (M p x)⁻¹ a a1 * sgqPd c (fun y => M p y a1 b1) x * (M p x)⁻¹ b1 b) := by
      intro a1 b1
      have h1 := ih hm' a a1
      have h2 : SgqCl U W (fun _ => 1) m (insert c.1 {f})
          (fun p x => sgqPd c (fun y => M p y a1 b1) x) := (hent (m + 1) hm a1 b1).2 c
      have h3 := ih hm' b1 b
      have P1 := sgq_mul w (b₁ := fun _ => 1) (b₂ := fun _ => 1) (fun _ => zero_le_one)
        (fun _ => zero_le_one) (E₁ := {f}) (E₂ := insert c.1 {f}) ⟨f, by simp⟩ h1 h2
      have P2 := sgq_mul w (b₁ := fun p => (fun _ : P => (1 : ℝ)) p * (fun _ : P => (1 : ℝ)) p)
        (b₂ := fun _ => 1) (fun p => by norm_num) (fun _ => zero_le_one)
        (E₁ := {f} ∪ insert c.1 {f}) (E₂ := {f}) ⟨f, by simp⟩ P1 h3
      refine sgq0_scale w (fun p => by norm_num)
        (sgq0_superset w (fun p => by norm_num) ⟨c.1, by simp⟩ ?_ P2)
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
      tauto
    have hpt : ∀ p, ∀ x ∈ U p, sgqPd c (fun y => (M p y)⁻¹ a b) x
        = (-1 : ℝ) * ∑ a1, ∑ b1, (M p x)⁻¹ a a1 * sgqPd c (fun y => M p y a1 b1) x
          * (M p x)⁻¹ b1 b := by
      intro p x hx
      rw [sgq3b_deriv (w.isOpen p) (fun a' b' => (hent 0 (Nat.zero_le _) a' b').1 p)
        (fun y hy => isUnit_iff_ne_zero.1 (hdet p y hy)) hx c a b]
      ring
    have hF : SgqCl U W (fun _ => 1) m (insert c.1 {f})
        (fun p x => (-1 : ℝ) * ∑ a1, ∑ b1, (M p x)⁻¹ a a1 * sgqPd c (fun y => M p y a1 b1) x
          * (M p x)⁻¹ b1 b) :=
      sgq0_const_mul hU (-1) (sgq3b_sum hU Finset.univ
        (f := fun a1 p x => ∑ b1, (M p x)⁻¹ a a1 * sgqPd c (fun y => M p y a1 b1) x
          * (M p x)⁻¹ b1 b)
        (fun a1 _ => sgq3b_sum hU Finset.univ
          (f := fun b1 p x => (M p x)⁻¹ a a1 * sgqPd c (fun y => M p y a1 b1) x
            * (M p x)⁻¹ b1 b)
          (fun b1 _ => hT a1 b1)))
    exact sgq0_congr hU (fun p x hx => (hpt p x hx).symm) hF

/-- Sum over the blocks: the Schur identity of the block. -/
theorem sgq3b_split (f : ι) (F : ι × κ → ℝ) :
    ∑ q, F q = ∑ a, F (f, a) + ∑ k ∈ Finset.univ.erase f, ∑ c, F (k, c) := by
  rw [Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ f)]

/-- The block of the inverse, as a matrix on `κ`. -/
noncomputable def sgq3b_Bf (A0 : Matrix (ι × κ) (ι × κ) ℝ) (f : ι) : Matrix κ κ ℝ :=
  fun a b => A0⁻¹ (f, a) (f, b)

/-- The coupling of the block through the other blocks, as a matrix on `κ`. -/
noncomputable def sgq3b_Zm (A0 : Matrix (ι × κ) (ι × κ) ℝ) (f : ι) : Matrix κ κ ℝ :=
  fun a b => ∑ k ∈ Finset.univ.erase f, ∑ c, A0 (f, a) (k, c) * A0⁻¹ (k, c) (f, b)

/-- One-block Schur identity: the block of the inverse is the inverse of the block
minus the coupling through the other blocks. -/
theorem sgq3b_schur (A0 : Matrix (ι × κ) (ι × κ) ℝ) (f : ι) (hA : IsUnit A0.det)
    (hD : IsUnit (sgqDiag A0 f).det) (a b : κ) :
    A0⁻¹ (f, a) (f, b) = (sgqDiag A0 f)⁻¹ a b
      - ∑ a', (sgqDiag A0 f)⁻¹ a a' * ∑ k ∈ Finset.univ.erase f, ∑ c,
          A0 (f, a') (k, c) * A0⁻¹ (k, c) (f, b) := by
  have hAB : A0 * A0⁻¹ = 1 := Matrix.mul_nonsing_inv A0 hA
  have key : sgqDiag A0 f * sgq3b_Bf A0 f = 1 - sgq3b_Zm A0 f := by
    ext a b
    have h1 := congrFun (congrFun hAB (f, a)) (f, b)
    rw [Matrix.mul_apply, sgq3b_split f] at h1
    rw [Matrix.mul_apply, Matrix.sub_apply]
    simp only [Matrix.one_apply, Prod.mk.injEq, true_and] at h1 ⊢
    simp only [sgqDiag, Matrix.submatrix_apply, sgq3b_Bf, sgq3b_Zm]
    linarith
  have hBf : sgq3b_Bf A0 f = (sgqDiag A0 f)⁻¹ - (sgqDiag A0 f)⁻¹ * sgq3b_Zm A0 f := by
    calc sgq3b_Bf A0 f = (sgqDiag A0 f)⁻¹ * (sgqDiag A0 f * sgq3b_Bf A0 f) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hD, one_mul]
      _ = (sgqDiag A0 f)⁻¹ * (1 - sgq3b_Zm A0 f) := by rw [key]
      _ = _ := by rw [Matrix.mul_sub, Matrix.mul_one]
  have := congrFun (congrFun hBf a) b
  rw [Matrix.sub_apply, Matrix.mul_apply] at this
  exact this

end RieszChaos.ProofsB
