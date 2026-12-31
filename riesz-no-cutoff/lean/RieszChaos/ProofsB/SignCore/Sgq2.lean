module

public import RieszChaos.ProofsB.SignCore.Sgq1

/-! # Q2: entries of the inverse, with all derivatives (helpers prefix `sgq2_`) -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ}
variable {β : P → ℝ} {A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ}
  {l : P → (ι × κ → ℝ) → ℝ}

/-- Smoothness of a determinant of a smooth matrix-valued map. -/
theorem sgq2_det_cd {V : Set (ι × κ → ℝ)} {M : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => M x i j) V) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (M x).det) V := by
  simp only [Matrix.det_apply]
  refine ContDiffOn.sum (fun σ _ => ?_)
  simp only [Units.smul_def, zsmul_eq_mul]
  refine contDiffOn_const.mul ?_
  have h := contDiffOn_prod' (𝕜 := ℝ) (t := (Finset.univ : Finset (ι × κ))) (s := V)
    (f := fun i x => M x (σ i) i) (fun i _ => hM (σ i) i)
  exact h.congr (fun x _ => by simp [Finset.prod_apply])

/-- Smoothness of the adjugate entries. -/
theorem sgq2_adj_cd {V : Set (ι × κ → ℝ)} {M : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => M x i j) V) (i j : ι × κ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (M x).adjugate i j) V := by
  simp only [Matrix.adjugate_apply]
  refine sgq2_det_cd (fun a b => ?_)
  by_cases h : a = j
  · simp only [Matrix.updateRow_apply, ite_eq_left_iff, h]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_apply, h, ite_false]
    exact hM a b

/-- Smoothness of the entries of the inverse where the determinant does not vanish. -/
theorem sgq2_inv_cd {V : Set (ι × κ → ℝ)} {M : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => M x i j) V)
    (hdet : ∀ x ∈ V, (M x).det ≠ 0) (i j : ι × κ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (M x)⁻¹ i j) V := by
  have e : (fun x => (M x)⁻¹ i j) = fun x => ((M x).det)⁻¹ * (M x).adjugate i j := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [e]
  exact ((sgq2_det_cd hM).inv hdet).mul (sgq2_adj_cd hM i j)

/-- The zero class. -/
theorem sgq2_zero (hU : ∀ p, IsOpen (U p)) {b : P → ℝ} {m : ℕ} {E : Finset ι} :
    SgqCl U W b m E (fun _ _ => (0 : ℝ)) := by
  induction m generalizing E with
  | zero => exact ⟨fun p => contDiffOn_const, 0, le_rfl, fun p x hx => by simp⟩
  | succ m ih =>
    refine ⟨⟨fun p => contDiffOn_const, 0, le_rfl, fun p x hx => by simp⟩, fun c => ?_⟩
    exact sgq0_congr hU (fun p x hx => by simp [sgqPd]) ih

/-- Finite sums of classes. -/
theorem sgq2_sum (hU : ∀ p, IsOpen (U p)) {b : P → ℝ} {m : ℕ} {E : Finset ι} {β : Type*}
    (s : Finset β) {f : β → P → (ι × κ → ℝ) → ℝ} (h : ∀ k ∈ s, SgqCl U W b m E (f k)) :
    SgqCl U W b m E (fun p x => ∑ k ∈ s, f k p x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact sgq2_zero hU
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact sgq0_add hU (h a (Finset.mem_insert_self _ _))
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

/-- The directional derivative of a finite sum. -/
theorem sgq2_pd_sum {x : ι × κ → ℝ} (c : ι × κ) {β : Type*} (s : Finset β)
    (f : β → (ι × κ → ℝ) → ℝ) (hf : ∀ m ∈ s, DifferentiableAt ℝ (f m) x) :
    sgqPd c (fun y => ∑ m ∈ s, f m y) x = ∑ m ∈ s, sgqPd c (f m) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgqPd]
  | @insert a s ha ih =>
    have e : (fun y => ∑ m ∈ insert a s, f m y) = fun y => f a y + ∑ m ∈ s, f m y := by
      funext y
      rw [Finset.sum_insert ha]
    rw [e]
    have hd : DifferentiableAt ℝ (fun y => ∑ m ∈ s, f m y) x := by
      have h0 := DifferentiableAt.sum (u := s) (A := f) (x := x)
        (fun m hm => hf m (Finset.mem_insert_of_mem hm))
      rw [Finset.sum_fn] at h0
      exact h0
    refine (sgq0_pd_add c (hf a (Finset.mem_insert_self _ _)) hd).trans ?_
    rw [ih (fun m hm => hf m (Finset.mem_insert_of_mem hm)), Finset.sum_insert ha]

/-- Derivative of an entry of the inverse, in the direction of the coordinate `c`:
the identity `A⁻¹ A = 1` differentiated, then multiplied by `A⁻¹`. -/
theorem sgq2_deriv {V : Set (ι × κ → ℝ)} (hV : IsOpen V)
    {A : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x i j) V)
    (hdet : ∀ x ∈ V, (A x).det ≠ 0) {x : ι × κ → ℝ} (hx : x ∈ V) (c i j : ι × κ) :
    sgqPd c (fun y => (A y)⁻¹ i j) x =
      -∑ a, ∑ b, (A x)⁻¹ i a * sgqPd c (fun y => A y a b) x * (A x)⁻¹ b j := by
  have hdA : ∀ a b, DifferentiableAt ℝ (fun y => A y a b) x :=
    fun a b => sgq0_diff hV (hA a b) hx
  have hdB : ∀ a b, DifferentiableAt ℝ (fun y => (A y)⁻¹ a b) x :=
    fun a b => sgq0_diff hV (sgq2_inv_cd hA hdet a b) hx
  have hid : ∀ y ∈ V, ∀ k l, ∑ m, A y k m * (A y)⁻¹ m l = (1 : Matrix (ι × κ) (ι × κ) ℝ) k l :=
    fun y hy k l => by
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet y hy))]
  have hBA : ∀ i k, ∑ m, (A x)⁻¹ i m * A x m k = (1 : Matrix (ι × κ) (ι × κ) ℝ) i k :=
    fun i k => by
      rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hdet x hx))]
  have hE : ∀ k l, ∑ m, (sgqPd c (fun y => A y k m) x * (A x)⁻¹ m l
      + A x k m * sgqPd c (fun y => (A y)⁻¹ m l) x) = 0 := by
    intro k l
    have hc := sgq0_pd_congr hV (g' := fun _ => (1 : Matrix (ι × κ) (ι × κ) ℝ) k l)
      (fun y hy => hid y hy k l) hx c
    rw [sgq2_pd_sum c _ (fun m y => A y k m * (A y)⁻¹ m l)
      (fun m _ => DifferentiableAt.mul (hdA k m) (hdB m l))] at hc
    have hterm : ∀ m, sgqPd c (fun y => A y k m * (A y)⁻¹ m l) x
        = sgqPd c (fun y => A y k m) x * (A x)⁻¹ m l
          + A x k m * sgqPd c (fun y => (A y)⁻¹ m l) x :=
      fun m => sgq0_pd_mul c (hdA k m) (hdB m l)
    rw [Finset.sum_congr rfl (fun m _ => hterm m)] at hc
    have hz : sgqPd c (fun _ => (1 : Matrix (ι × κ) (ι × κ) ℝ) k l) x = 0 := by
      simp [sgqPd]
    rw [hz] at hc
    exact hc
  have hsplit : ∀ m j, ∑ k, A x m k * sgqPd c (fun y => (A y)⁻¹ k j) x
      = -∑ k, sgqPd c (fun y => A y m k) x * (A x)⁻¹ k j := by
    intro m j
    have h := hE m j
    rw [Finset.sum_add_distrib] at h
    linarith
  calc sgqPd c (fun y => (A y)⁻¹ i j) x
      = ∑ k, (1 : Matrix (ι × κ) (ι × κ) ℝ) i k * sgqPd c (fun y => (A y)⁻¹ k j) x := by
        simp [Matrix.one_apply]
    _ = ∑ k, (∑ m, (A x)⁻¹ i m * A x m k) * sgqPd c (fun y => (A y)⁻¹ k j) x := by
        simp only [hBA]
    _ = ∑ m, (A x)⁻¹ i m * ∑ k, A x m k * sgqPd c (fun y => (A y)⁻¹ k j) x := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
    _ = ∑ m, (A x)⁻¹ i m * (-∑ k, sgqPd c (fun y => A y m k) x * (A x)⁻¹ k j) := by
        simp only [hsplit]
    _ = -∑ a, ∑ b, (A x)⁻¹ i a * sgqPd c (fun y => A y a b) x * (A x)⁻¹ b j := by
        simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, mul_assoc]

/-- The order-zero part of the entries of the inverse. -/
theorem sgq2_lvl0 {M : ℕ} (d : SgqData M U W β A l) (i j : ι × κ) :
    (∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (A p x)⁻¹ i j) (U p)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p,
        |(A p x)⁻¹ i j| ≤ C * (fun _ : P => (1 : ℝ)) p * W p {i.1, j.1} x := by
  obtain ⟨C, hC0, hC⟩ := d.inv
  refine ⟨fun p => sgq2_inv_cd (M := A p) (fun a b => (d.entry 0 (Nat.zero_le _) a b).1 p)
    (fun x hx => isUnit_iff_ne_zero.1 (d.det p x hx)) i j, C, hC0, fun p x hx => ?_⟩
  show |(A p x)⁻¹ i j| ≤ C * 1 * W p {i.1, j.1} x
  rw [mul_one]
  exact hC p x hx i j

/-- Q2. Entries of the inverse, with all derivatives. -/
theorem sgq_inv {M : ℕ} (w : SgqWeight U W) (d : SgqData M U W β A l) (m : ℕ) (hm : m ≤ M) (i j : ι × κ) :
    SgqCl U W (fun _ => 1) m {i.1, j.1} (fun p x => (A p x)⁻¹ i j) := by
  have hU := w.isOpen
  induction m generalizing i j with
  | zero => exact sgq2_lvl0 d i j
  | succ m ih =>
    refine ⟨sgq2_lvl0 d i j, fun c => ?_⟩
    have hT : ∀ a b : ι × κ, SgqCl U W (fun _ => 1) m (insert c.1 {i.1, j.1})
        (fun p x => (A p x)⁻¹ i a * sgqPd c (fun y => A p y a b) x * (A p x)⁻¹ b j) := by
      intro a b
      have h1 := ih (by omega) i a
      have h2 : SgqCl U W (fun _ => 1) m (insert c.1 {a.1, b.1})
          (fun p x => sgqPd c (fun y => A p y a b) x) := (d.entry (m + 1) hm a b).2 c
      have h3 := ih (by omega) b j
      have P1 := sgq_mul w (b₁ := fun _ => 1) (b₂ := fun _ => 1) (fun _ => zero_le_one)
        (fun _ => zero_le_one) ⟨a.1, by simp⟩ h1 h2
      have P2 := sgq_mul w (b₁ := fun p => (fun _ : P => (1 : ℝ)) p * (fun _ : P => (1 : ℝ)) p)
        (b₂ := fun _ => 1) (fun p => by norm_num) (fun _ => zero_le_one) ⟨b.1, by simp⟩ P1 h3
      refine sgq0_scale w (fun p => by norm_num)
        (sgq0_superset w (fun p => by norm_num) ⟨c.1, by simp⟩ ?_ P2)
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
      tauto
    have hF : SgqCl U W (fun _ => 1) m (insert c.1 {i.1, j.1})
        (fun p x => (-1 : ℝ) * ∑ a, ∑ b, (A p x)⁻¹ i a * sgqPd c (fun y => A p y a b) x
          * (A p x)⁻¹ b j) :=
      sgq0_const_mul hU (-1) (sgq2_sum hU Finset.univ
        (f := fun a p x => ∑ b, (A p x)⁻¹ i a * sgqPd c (fun y => A p y a b) x * (A p x)⁻¹ b j)
        (fun a _ => sgq2_sum hU Finset.univ
          (f := fun b p x => (A p x)⁻¹ i a * sgqPd c (fun y => A p y a b) x * (A p x)⁻¹ b j)
          (fun b _ => hT a b)))
    have hpt : ∀ p, ∀ x ∈ U p, sgqPd c (fun y => (A p y)⁻¹ i j) x
        = (-1 : ℝ) * ∑ a, ∑ b, (A p x)⁻¹ i a * sgqPd c (fun y => A p y a b) x * (A p x)⁻¹ b j := by
      intro p x hx
      rw [sgq2_deriv (w.isOpen p) (A := A p) (fun a b => (d.entry 0 (Nat.zero_le _) a b).1 p)
        (fun y hy => isUnit_iff_ne_zero.1 (d.det p y hy)) hx c i j]
      ring
    exact sgq0_congr hU (fun p x hx => (hpt p x hx).symm) hF

end RieszChaos.ProofsB
