module

public import RieszChaos.ProofsB.SignCore.Sgq5B

/-! # SGQ Q5. Crude bound for a bounded smooth amplitude (weights `≡ 1`). -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ} {β : P → ℝ}
  {A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ} {l : P → (ι × κ → ℝ) → ℝ}

/-- One adjoint step lowers the number of derivatives by one. -/
theorem sgq5_adj {M : ℕ} (w : SgqWeight U W) (d : SgqData M U W β A l) (e : ι × κ) (n : ℕ)
    (hn : n + 1 ≤ M) {φ : P → (ι × κ → ℝ) → ℝ} (hφ : sgq5Cr U (n + 1) Finset.univ φ) :
    sgq5Cr U n Finset.univ (fun p => sgqAdj (A p) (l p) e (φ p)) := by
  have hU := w.isOpen
  have hG : ∀ c : ι × κ, sgq5Cr U (n + 1) Finset.univ (fun p x => (A p x)⁻¹ c e * φ p x) :=
    fun c => sgq5_mul hU (n + 1) Finset.univ _ _ (sgq5_inv w d (n + 1) hn c e) hφ
  have hT1 : ∀ c : ι × κ, sgq5Cr U n Finset.univ
      (fun p => sgqPd c (fun y => (A p y)⁻¹ c e * φ p y)) :=
    fun c => sgq5_indep U n (insert c.1 Finset.univ) _ _ ((hG c).2 c)
  have hT1sum : sgq5Cr U n Finset.univ
      (fun p x => ∑ c, sgqPd c (fun y => (A p y)⁻¹ c e * φ p y) x) :=
    sgq5_fsum hU n Finset.univ (fun c p x => sgqPd c (fun y => (A p y)⁻¹ c e * φ p y) x)
      Finset.univ (fun c _ => hT1 c)
  have hdl : ∀ c : ι × κ, sgq5Cr U n Finset.univ
      (fun p x => (A p x)⁻¹ c e * sgqPd c (l p) x) :=
    fun c => sgq5_mul hU n Finset.univ _ _ (sgq5_inv w d n (by omega) c e) (sgq5_dens w d n (by omega) c)
  have hsum2 : sgq5Cr U n Finset.univ
      (fun p x => ∑ c, (A p x)⁻¹ c e * sgqPd c (l p) x) :=
    sgq5_fsum hU n Finset.univ (fun c p x => (A p x)⁻¹ c e * sgqPd c (l p) x) Finset.univ
      (fun c _ => hdl c)
  have hφn : sgq5Cr U n Finset.univ φ := sgq5_mono U n Finset.univ φ hφ
  have T2 : sgq5Cr U n Finset.univ
      (fun p x => φ p x * ∑ c, (A p x)⁻¹ c e * sgqPd c (l p) x) :=
    sgq5_mul hU n Finset.univ _ _ hφn hsum2
  have hS := sgq5_sum U hU n Finset.univ _ _
    (sgq5_scal U hU (-1) n Finset.univ _ hT1sum) (sgq5_scal U hU (-1) n Finset.univ _ T2)
  exact sgq5_congr U hU n Finset.univ _ _
    (fun p y _ => by simp only [sgqAdj]; ring) hS

/-- Q5. Crude bound for any bounded smooth amplitude, e.g. with a cut-off. -/
theorem sgq_crude {M : ℕ} (w : SgqWeight U W) (d : SgqData M U W β A l) (es : List (ι × κ))
    (hM : es.length + 2 ≤ M) {φ : P → (ι × κ → ℝ) → ℝ}
    (hφ : SgqCl U (fun _ _ _ => 1) (fun _ => 1) es.length Finset.univ φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p, |sgqAdjs (A p) (l p) es (φ p) x| ≤ C := by
  have hU := w.isOpen
  have key : ∀ (es : List (ι × κ)) (φ : P → (ι × κ → ℝ) → ℝ),
      sgq5Cr U es.length Finset.univ φ → es.length + 2 ≤ M →
        sgq5Cr U 0 Finset.univ (fun p => sgqAdjs (A p) (l p) es (φ p)) := by
    intro es
    induction es with
    | nil => intro φ h _; exact h
    | cons e es ih =>
      intro φ h hM'
      have hφ' : sgq5Cr U (es.length + 1) Finset.univ φ := h
      have hstep := sgq5_adj w d e es.length (by simp only [List.length_cons] at hM'; omega) hφ'
      exact ih (fun p => sgqAdj (A p) (l p) e (φ p)) hstep
        (by simp only [List.length_cons] at hM'; omega)
  obtain ⟨C, hC0, hC⟩ := (key es φ hφ hM).2
  refine ⟨C, hC0, fun p x hx => ?_⟩
  have h1 := hC p x hx
  simp only [mul_one] at h1
  exact h1

end RieszChaos.ProofsB
