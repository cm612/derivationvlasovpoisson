module

public import RieszChaos.ProofsB.SignCore.Sgq4B4

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {M : ℕ} {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ} {β : P → ℝ}
  {A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ} {l : P → (ι × κ → ℝ) → ℝ}
variable {Δ : ι → P → (ι × κ → ℝ) → ℝ}

/-- One adjoint of a function of `SgqSt`, on `U`. -/
theorem sgq4_adj_st (w : SgqWeight U W) (d : SgqData M U W β A l)
    (hβ : ∀ p, 0 ≤ β p ∧ β p ≤ 1) (hΔ : SgqFactor M U W β Δ) {S : Finset ι} {m : ℕ}
    (hm : m + 2 ≤ M) {e : ι × κ} (he : e.1 ∉ S) {φ : P → (ι × κ → ℝ) → ℝ}
    (hφ : SgqSt U W β Δ S (m + 1) φ) :
    ∃ ψ : P → (ι × κ → ℝ) → ℝ, SgqSt U W β Δ (insert e.1 S) m ψ ∧
      ∀ p, ∀ x ∈ U p, ψ p x = sgqAdj (A p) (l p) e (φ p) x := by
  induction hφ with
  | zero =>
    refine ⟨fun _ _ => 0, SgqSt.zero, fun p x hx => ?_⟩
    simp [sgqAdj, sgqPd]
  | term c g h =>
    obtain ⟨c₀, c₁, hc₀, hc₁, hco⟩ := sgq_coeff w d m (by omega) e
    have hX : ∀ c' : ι × κ, SgqSt U W β Δ (insert e.1 S) m
        (fun p x => ∑ r1, (A p x)⁻¹ c' e * (∏ j ∈ Finset.univ.erase r1, g j p x) *
          sgqPd c' (g r1 p) x) := fun c' =>
      sgq4_sum (f := fun r1 p x => (A p x)⁻¹ c' e * (∏ j ∈ Finset.univ.erase r1, g j p x) *
        sgqPd c' (g r1 p) x) Finset.univ (fun r1 _ => sgq4_B1 w d hβ hΔ hm he h c' r1)
    have hXall : SgqSt U W β Δ (insert e.1 S) m
        (fun p x => ∑ c', ∑ r1, (A p x)⁻¹ c' e * (∏ j ∈ Finset.univ.erase r1, g j p x) *
          sgqPd c' (g r1 p) x) :=
      sgq4_sum (f := fun c' p x => ∑ r1, (A p x)⁻¹ c' e * (∏ j ∈ Finset.univ.erase r1, g j p x) *
        sgqPd c' (g r1 p) x) Finset.univ (fun c' _ => hX c')
    have hT2 := sgq4_T2 w hβ hΔ hm he h hc₀
    have hT3 := sgq4_sum (f := fun k p x => c₁ k p x * ∏ r, g r p x) (Finset.univ.erase e.1)
      (fun k hk => sgq4_T3 w hβ hΔ hm he h (Finset.ne_of_mem_erase hk)
        (hc₁ k (Finset.ne_of_mem_erase hk)))
    have hY := SgqSt.add hT2 hT3
    refine ⟨fun p x => -(∑ c', ∑ r1, (A p x)⁻¹ c' e * (∏ j ∈ Finset.univ.erase r1, g j p x) *
        sgqPd c' (g r1 p) x) + -((c₀ p x * ∏ r, g r p x) +
        ∑ k ∈ Finset.univ.erase e.1, c₁ k p x * ∏ r, g r p x),
      SgqSt.add (SgqSt.neg hXall) (SgqSt.neg hY), fun p x hx => ?_⟩
    have hd : ∀ r, DifferentiableAt ℝ (g r p) x := fun r =>
      sgq0_diff (w.isOpen p) (sgq4_fac_smooth hΔ (h r) p) hx
    have hφd : DifferentiableAt ℝ (fun y => ∏ r, g r p y) x :=
      (HasFDerivAt.finsetProd (fun r _ => (hd r).hasFDerivAt)).differentiableAt
    rw [sgq4_adj_coeff (A p) (l p) e (fun y => ∏ r, g r p y) x
      (c₀ p x + ∑ k ∈ Finset.univ.erase e.1, c₁ k p x) (fun c => sgq4_inv_diff w d p hx c e)
      hφd (hco p x hx)]
    have hsum : ∀ c', (A p x)⁻¹ c' e * sgqPd c' (fun y => ∏ r, g r p y) x =
        ∑ r1, (A p x)⁻¹ c' e * (∏ j ∈ Finset.univ.erase r1, g j p x) * sgqPd c' (g r1 p) x := by
      intro c'
      rw [sgq4_pd_prod (fun r => g r p) c' (fun r => hd r), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    have hY2 : (∏ j, g j p x) * (c₀ p x + ∑ k ∈ Finset.univ.erase e.1, c₁ k p x) =
        c₀ p x * ∏ j, g j p x + ∑ k ∈ Finset.univ.erase e.1, c₁ k p x * ∏ j, g j p x := by
      rw [mul_add, Finset.mul_sum, mul_comm (∏ j, g j p x) (c₀ p x)]
      congr 1
      exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    simp only [hsum]
    rw [hY2]
    ring
  | @add φ1 φ2 h1 h2 ih1 ih2 =>
    obtain ⟨ψ1, s1, e1⟩ := ih1
    obtain ⟨ψ2, s2, e2⟩ := ih2
    refine ⟨fun p x => ψ1 p x + ψ2 p x, SgqSt.add s1 s2, fun p x hx => ?_⟩
    have hd1 : DifferentiableAt ℝ (φ1 p) x := sgq0_diff (w.isOpen p) (sgq4_st_smooth hΔ h1 p) hx
    have hd2 : DifferentiableAt ℝ (φ2 p) x := sgq0_diff (w.isOpen p) (sgq4_st_smooth hΔ h2 p) hx
    show ψ1 p x + ψ2 p x = sgqAdj (A p) (l p) e (fun y => φ1 p y + φ2 p y) x
    rw [sgq4_adj_add (A p) (l p) e (φ1 p) (φ2 p) x (fun c => sgq4_inv_diff w d p hx c e) hd1 hd2,
      e1 p x hx, e2 p x hx]
  | @neg φ0 h0 ih0 =>
    obtain ⟨ψ0, s0, e0⟩ := ih0
    refine ⟨fun p x => -ψ0 p x, SgqSt.neg s0, fun p x hx => ?_⟩
    have hd0 : DifferentiableAt ℝ (φ0 p) x := sgq0_diff (w.isOpen p) (sgq4_st_smooth hΔ h0 p) hx
    show -ψ0 p x = sgqAdj (A p) (l p) e (fun y => -φ0 p y) x
    rw [sgq4_adj_neg (A p) (l p) e (φ0 p) x (fun c => sgq4_inv_diff w d p hx c e) hd0, e0 p x hx]
  | @congr φ0 ψ0 h0 hc ih0 =>
    obtain ⟨ψ', s', e'⟩ := ih0
    refine ⟨ψ', s', fun p x hx => ?_⟩
    rw [e' p x hx]
    exact sgq4_adj_congr (A p) (l p) e (w.isOpen p) (fun y hy => (hc p y hy).symm) hx

end RieszChaos.ProofsB
