module

public import ChaosF.Section3.Proofs.WkData
public import ChaosF.Section3.WorkUnif
public import RepulsiveChaos.Stress.Rest.Growing.Defs
public import RepulsiveChaos.Stress.Rest.Budgets

/-! # Part F, `sel:signed`: the abstract kernel and the four intermediate statements (prefix `ws_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work RepulsiveChaos MeasureTheory Set Finset Filter Topology
open Classical

/-- Operators on `Pos`. -/
abbrev ws_Op := Pos →L[ℝ] Pos

/-! ## Abstract kernels in the units of Part D -/

section Abstract

variable [ProfileFamily] {n : ℕ}

/-- A kernel which is absolutely continuous in time: one self-adjoint operator for each particle. -/
structure ws_Ker (p : StressParams) (a : StressPaths n) (Cs : ℝ) (M M' : Fin n → ℝ → ws_Op) (Q : Fin n → ℝ → ℝ) : Prop where
  nonneg : 0 ≤ Cs
  symm : ∀ j, ∀ t ∈ Icc 0 p.T, ∀ x y, inner ℝ (M j t x) y = inner ℝ x (M j t y)
  bound : ∀ j, ∀ t ∈ Icc 0 p.T, ‖M j t‖ ≤ Cs
  ac : ∀ j, AbsolutelyContinuousOnInterval (M j) 0 p.T
  deriv : ∀ j, ∀ᵐ t, t ∈ Ioo 0 p.T → HasDerivAt (M j) (M' j t) t ∧ ‖M' j t‖ ≤ Q j t + Cs * ‖dimAccel p a t j‖
  Qint : ∀ j, IntegrableOn (Q j) (Icc 0 p.T)
  Q0 : ∀ j t, 0 ≤ Q j t

/-- A kernel which is `C¹` in time between the finitely many jump times of `J`. -/
structure ws_PKer (p : StressParams) (a : StressPaths n) (Cs : ℝ) (J : Finset ℝ) (M M' : Fin n → ℝ → ws_Op)
    (Q : Fin n → ℝ → ℝ) : Prop where
  nonneg : 0 ≤ Cs
  jumps : ∀ τ ∈ J, τ ∈ Ioo 0 p.T
  piece : ∀ x y, 0 ≤ x → x < y → y ≤ p.T → Disjoint (Ioo x y) (J : Set ℝ) → ∀ j, ∃ K K' : ℝ → ws_Op,
    (∀ t ∈ Icc x y, HasDerivWithinAt K (K' t) (Icc x y) t) ∧ ContinuousOn K' (Icc x y) ∧ EqOn K (M j) (Ioo x y)
  symm : ∀ j, ∀ t ∈ Ioo 0 p.T, t ∉ J → ∀ x y, inner ℝ (M j t x) y = inner ℝ x (M j t y)
  bound : ∀ j, ∀ t ∈ Ioo 0 p.T, t ∉ J → ‖M j t‖ ≤ Cs
  deriv : ∀ j, ∀ t ∈ Ioo 0 p.T, t ∉ J → HasDerivAt (M j) (M' j t) t ∧ ‖M' j t‖ ≤ Q j t + Cs * ‖dimAccel p a t j‖
  Qint : ∀ j, IntegrableOn (Q j) (Icc 0 p.T)
  Q0 : ∀ j t, 0 ≤ Q j t

/-- The signed velocity work of the kernel on the growing set, each pair once, the kernel at the second particle. -/
noncomputable def ws_work (p : StressParams) (a : StressPaths n) (m : ℝ → Finset (Fin n)) (M : Fin n → ℝ → ws_Op) : ℝ :=
  ∫ t in Icc 0 p.T, ∑ i ∈ m t, ∑ l ∈ (m t).filter (fun l => i < l),
    dimForce p (relR a t i l) * stressPsi (relV a t i l) * inner ℝ (relN a t i l) (M l t (relV a t i l))

/-- The budgets of the growing corollary. -/
noncomputable def ws_X (p : StressParams) (a : StressPaths n) : ℝ :=
  p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
    p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal

/-- The cost of the free derivative. -/
noncomputable def ws_Qint (p : StressParams) (a : StressPaths n) (m : ℝ → Finset (Fin n)) (Q : Fin n → ℝ → ℝ) : ℝ :=
  ∫ t in Icc 0 p.T, ∑ i ∈ m t, ∑ l ∈ (m t).filter (fun l => i < l), p.lam * stressMu (relR a t i l) * Q l t

/-- The norm of the jump of the kernel of particle `j` at time `t`. -/
noncomputable def ws_jumpNorm (M : Fin n → ℝ → ws_Op) (j : Fin n) (t : ℝ) : ℝ :=
  ‖limUnder (𝓝[>] t) (M j) - limUnder (𝓝[<] t) (M j)‖

/-- The cost of the jumps. -/
noncomputable def ws_Jsum (p : StressParams) (a : StressPaths n) (m : ℝ → Finset (Fin n)) (M : Fin n → ℝ → ws_Op)
    (J : Finset ℝ) : ℝ :=
  ∑ t ∈ J, ∑ i ∈ m t, ∑ l ∈ (m t).filter (fun l => i < l), p.lam * stressMu (relR a t i l) * ws_jumpNorm M l t

end Abstract

/-- The growing corollary with an abstract `AC` kernel, in budget form. -/
def ws_kernelStmt [ProfileFamily] : Prop :=
  ∀ sigma B : ℝ, 0 < sigma → sigma < 1 → 0 ≤ B → ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    p.sigma = sigma → p.extBound = B → StressData p a → ∀ (m : ℝ → Finset (Fin n)), GrowingList p m →
    ∀ (Cs : ℝ) (M M' : Fin n → ℝ → ws_Op) (Q : Fin n → ℝ → ℝ), ws_Ker p a Cs M M' Q →
      |ws_work p a m M| ≤ C * Cs * ws_X p a + C * ws_Qint p a m Q

/-- Passage from `AC` kernels to kernels with finitely many jumps (the list `m` is right continuous at the jumps). -/
def ws_jumpStmt [ProfileFamily] : Prop :=
  ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a → ∀ (m : ℝ → Finset (Fin n)), GrowingList p m →
    ∀ (Cs C : ℝ) (J : Finset ℝ) (M M' : Fin n → ℝ → ws_Op) (Q : Fin n → ℝ → ℝ), 0 ≤ C → ws_PKer p a Cs J M M' Q →
    (∀ τ ∈ J, ∀ᶠ t in 𝓝[>] τ, m t = m τ) →
    (∀ (K K' : Fin n → ℝ → ws_Op) (R : Fin n → ℝ → ℝ), ws_Ker p a Cs K K' R →
      |ws_work p a m K| ≤ C * Cs * ws_X p a + C * ws_Qint p a m R) →
    |ws_work p a m M| ≤ C * Cs * ws_X p a + C * ws_Qint p a m Q + C * ws_Jsum p a m M J

/-! ## The physical side -/

variable {N : ℕ}

/-- `𝒵_v` with `ψ(w/U) H_g(Z_l) w` in place of the increment of `A_g`. -/
noncomputable def ws_Zpsi (ζ : ℝ → ℝ) (P : Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ)
    (g : ℝ → Phase → ℝ) : ℝ :=
  pairs (Sparse.members A entry) tf fun u i l =>
    stressPsi (P.U⁻¹ • ((γ u i).2 - (γ u l).2)) *
      Hg g u (γ u l).1 (γ u l).2 ((γ u i).2 - (γ u l).2) (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))

/-- The reduction of `𝒵_v` to the Hessian at the second endpoint. -/
def ws_redStmt : Prop :=
  ∀ {N : ℕ} (ζ : ℝ → ℝ) (P : Pars) (Δ C₀ : ℝ) (D : ℕ) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ),
    Cutoff ζ → Work.Data ζ P Δ C₀ D A entry γ tf → 2 ≤ N → ∀ (g : ℝ → Phase → ℝ) (J : Finset ℝ) (Cg : ℝ), Test tf g J →
    (∀ u ∈ Icc 0 tf, ∀ x v, Box N (2 * D) x v → ‖Hg g u x v‖ + P.U * ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ ≤ Cg) →
    |Zv ζ P A entry γ tf g - ws_Zpsi ζ P A entry γ tf g| ≤
      10 * Cg * pairs (fun _ => A) tf (fun u i l => Sparse.pairF ζ P.ε (γ u) i l * ‖(γ u i).2 - (γ u l).2‖ *
        min 1 (‖(γ u i).2 - (γ u l).2‖ / P.U))

/-- The identification of the dual of `Pos` with `Pos`, as a real linear map. -/
noncomputable def ws_riesz : (Pos →L[ℝ] ℝ) →L[ℝ] Pos :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => (InnerProductSpace.toDual ℝ Pos).symm f
      map_add' := fun f g => map_add _ f g
      map_smul' := fun c f => by simp }

/-- The kernel of the test in the units: `H_g` at the position and velocity of the particle `e j`, as an operator. -/
noncomputable def ws_M (P : Pars) (γ : ℝ → Config N) (tf : ℝ) (g : ℝ → Phase → ℝ) {n : ℕ} (e : Fin n → Fin N) (j : Fin n)
    (τ : ℝ) : ws_Op :=
  ws_riesz.comp (Hg g (wk_cl tf (τ * (P.ε / P.U))) (γ (wk_cl tf (τ * (P.ε / P.U))) (e j)).1
    (γ (wk_cl tf (τ * (P.ε / P.U))) (e j)).2)

/-- `|D H_g|` along the particle `e j`, in the units. -/
noncomputable def ws_Q (P : Pars) (γ : ℝ → Config N) (tf : ℝ) (g : ℝ → Phase → ℝ) {n : ℕ} (e : Fin n → Fin N) (j : Fin n)
    (τ : ℝ) : ℝ :=
  (P.ε / P.U) * ‖DHg g (wk_cl tf (τ * (P.ε / P.U))) (γ (wk_cl tf (τ * (P.ε / P.U))) (e j)).1
    (γ (wk_cl tf (τ * (P.ε / P.U))) (e j)).2‖

/-- The jump times inside `(0,tf)` in the units. -/
noncomputable def ws_J (P : Pars) (tf : ℝ) (J : Finset ℝ) : Finset ℝ :=
  (J.filter fun t => t ∈ Ioo 0 tf).image fun t => t * (P.U / P.ε)

/-- The kernel of a `Work.Test` along the trajectory is a piecewise `C¹` kernel. -/
def ws_hessStmt [ProfileFamily] : Prop :=
  ∀ {N : ℕ} (ζ : ℝ → ℝ) (P : Pars) (Δ C₀ delta : ℝ) (D : ℕ) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ),
    Cutoff ζ → ProfileFamily.g N sigmaStar = cutG ζ sigmaStar → Work.Data ζ P Δ C₀ D A entry γ tf → 2 ≤ N →
    ∀ (g : ℝ → Phase → ℝ) (J : Finset ℝ) (Cg : ℝ), Test tf g J →
    (∀ u ∈ Icc 0 tf, ∀ x v, Box N (2 * D) x v → ‖Hg g u x v‖ + P.U * ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ ≤ Cg) →
    ∃ M' : Fin A.card → ℝ → ws_Op,
      ws_PKer (wk_params N P tf D delta C₀) (wk_apaths ζ P A γ tf) Cg (ws_J P tf J) (ws_M P γ tf g (wk_emb A)) M'
        (ws_Q P γ tf g (wk_emb A)) ∧
      ∀ t ∈ J, t ∈ Ioo 0 tf → ∀ j : Fin A.card, ws_jumpNorm (ws_M P γ tf g (wk_emb A)) j (t * (P.U / P.ε)) ≤
        ‖Work.jump g t (γ t (wk_emb A j)).1 (γ t (wk_emb A j)).2‖

end ChaosF.Proofs
