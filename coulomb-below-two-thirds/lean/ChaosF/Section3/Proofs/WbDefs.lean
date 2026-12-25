module

public import ChaosF.Section3.WorkUnif
public import ChaosF.Gen.DensBasicC

/-! # Part F, the score and the transported bumps: the intermediate statements (prefix `wb_`)

`ZB(∇_v g) = Zv(g) + spatial part` (`wb_splitStmt`).  The jumps of the bumps are paid by the self-majorant `g_+ = bumps wb_beta`, whose removed values
are bounded by free transport (`wb_massStmt`) and then absorbed (`III:cor:bumps`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work MeasureTheory Set Finset Filter Topology
open Classical

/-- The self-majorant `β(a) = exp(-√(1+|a|²))`. -/
noncomputable def wb_beta (a : Pos) : ℝ := Real.exp (-Real.sqrt (1 + ‖a‖ ^ 2))

/-- A window whose derivatives through order three are bounded by `K β`. -/
structure wb_Window (w : Pos → ℝ) (K : ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) w
  bound : ∀ j ≤ 3, ∀ a, ‖iteratedFDeriv ℝ j w a‖ ≤ K * wb_beta a

/-- The summand of the label `α` in `Work.bumps`. -/
noncomputable def wb_val {n : ℕ} (w : Pos → ℝ) (ℓ V : ℝ) (c : Fin n → Phase) (spatial : Prop) (α : Fin n) (u : ℝ) (z : Phase) : ℝ :=
  (if spatial then w ((2 * ℓ)⁻¹ • (z.1 - u • z.2 - (c α).1)) else 1) * w (V⁻¹ • (z.2 - (c α).2))

theorem wb_bumps_eq {n : ℕ} (w : Pos → ℝ) (ℓ V : ℝ) (c : Fin n → Phase) (t : Fin n → ℝ) (spatial : Prop) (u : ℝ) (z : Phase) :
    bumps w ℓ V c t spatial u z = ∑ α ∈ Finset.univ.filter (fun α => u < t α), wb_val w ℓ V c spatial α u z := rfl

/-- The velocity gradient of a scalar test. -/
noncomputable def wb_grad (g : ℝ → Phase → ℝ) : ℝ → Phase → Pos := fun u z => gradient (fun v => g u (z.1, v)) z.2

/-- The two windows. -/
def wb_winStmt : Prop :=
  (∃ K : ℝ, 0 ≤ K ∧ wb_Window wb_beta K) ∧
  ∀ ψ : Pos → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → (∀ x, ‖x‖ ≤ 5 → ψ x = 1) → (∀ x, 10 ≤ ‖x‖ → ψ x = 0) → (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) →
    ∃ K : ℝ, 0 ≤ K ∧ wb_Window ψ K

/-- Packing: exponentials centred at `1`-separated points have a bounded sum. -/
def wb_packStmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E], ∃ B : ℝ, 0 ≤ B ∧
    ∀ (n : ℕ) (p : Fin n → E), (∀ α α', α ≠ α' → 1 ≤ ‖p α - p α'‖) → ∀ q : E, ∑ α, Real.exp (-‖q - p α‖) ≤ B

/-- The calculus of the bumps. -/
structure wb_BumpFacts {n : ℕ} (w : Pos → ℝ) (ℓ V U tf Cb : ℝ) (c : Fin n → Phase) (t : Fin n → ℝ) (spatial : Prop) : Prop where
  test : Work.Test tf (bumps w ℓ V c t spatial) (Finset.univ.image t)
  hess : ∀ u ∈ Icc 0 tf, ∀ x v, ‖Hg (bumps w ℓ V c t spatial) u x v‖ +
    U * ‖iteratedFDeriv ℝ 3 (fun v => bumps w ℓ V c t spatial u (x, v)) v‖ ≤ Cb / V ^ 2
  mixed : ∀ u ∈ Icc 0 tf, ∀ v x x', ‖Ag (bumps w ℓ V c t spatial) u x v - Ag (bumps w ℓ V c t spatial) u x' v‖ ≤
    (if spatial then Cb / (2 * ℓ * V) else 0) * ‖x - x'‖
  dh : ∀ u ∈ Ioo 0 tf, u ∉ Finset.univ.image t → ∀ x v, ‖DHg (bumps w ℓ V c t spatial) u x v‖ ≤ (if spatial then Cb / (2 * ℓ * V) else 0)
  jumps : ∀ τ ∈ Finset.univ.image t, ∀ x v, ‖Work.jump (bumps w ℓ V c t spatial) τ x v‖ ≤
    Cb / V ^ 2 * ∑ α ∈ Finset.univ.filter (fun α => t α = τ), wb_val wb_beta ℓ V c spatial α τ (x, v)
  grad : ∀ α, ∀ u ∈ Icc 0 tf, ∀ x v, ‖fderiv ℝ (fun v => wb_val w ℓ V c spatial α u (x, v)) v‖ ≤
    Cb / V * wb_val wb_beta ℓ V c spatial α u (x, v)

def wb_bumpStmt : Prop :=
  ∀ K B : ℝ, 0 ≤ K → 0 ≤ B → ∃ Cb : ℝ, 0 < Cb ∧ ∀ (w : Pos → ℝ), wb_Window w K → ∀ (ℓ V U tf : ℝ) (spatial : Prop),
    0 < ℓ → 0 < U → U ≤ V → 0 ≤ tf → (spatial → tf ≤ 2 * ℓ / V) → ∀ (n : ℕ) (c : Fin n → Phase) (t : Fin n → ℝ), (∀ α, t α ∈ Icc 0 tf) →
      (∀ u z, ∑ α, wb_val wb_beta ℓ V c spatial α u z ≤ B) → wb_BumpFacts w ℓ V U tf Cb c t spatial

/-- `sel:price` on the growing set. -/
def wb_priceStmt : Prop :=
  ∀ {N : ℕ} {ζ : ℝ → ℝ} {P : Pars} {Δ C₀ : ℝ} {D : ℕ} {A : Finset (Fin N)} {entry : Fin N → ℝ} {γ : ℝ → Config N} {tf Λ : ℝ},
    Work.Data ζ P Δ C₀ D A entry γ tf → 0 ≤ Λ → FixedBounds ζ P A γ tf Λ →
    IntervalIntegrable (fun u => ∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
        s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε)) volume 0 tf ∧
    pairs (Sparse.members A entry) tf (fun u i l => s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε)) ≤ Λ * P.k ^ 2 * s P N ^ 2 * tf

/-- `ZB(∇_v g) = Zv(g) + spatial part`, the latter paid by the price of the pairs. -/
def wb_splitStmt : Prop :=
  ∀ {N : ℕ} {ζ : ℝ → ℝ} {P : Pars} {Δ C₀ : ℝ} {D : ℕ} {A : Finset (Fin N)} {entry : Fin N → ℝ} {γ : ℝ → Config N} {tf Λ M : ℝ},
    Cutoff ζ → Work.Data ζ P Δ C₀ D A entry γ tf → 0 ≤ Λ → FixedBounds ζ P A γ tf Λ → ∀ (g : ℝ → Phase → ℝ) (J : Finset ℝ), Work.Test tf g J →
      0 ≤ M → (∀ u ∈ Icc 0 tf, ∀ v x x', ‖Ag g u x v - Ag g u x' v‖ ≤ M * ‖x - x'‖) →
      |ZB ζ P A entry γ tf (wb_grad g)| ≤ |Zv ζ P A entry γ tf g| + 4 * M * Λ * P.k ^ 2 * s P N ^ 2 * tf

/-- The removed values of the majorant: free transport and positivity. -/
def wb_massStmt : Prop :=
  ∀ {N : ℕ} {ζ : ℝ → ℝ} {P : Pars} {Δ C₀ : ℝ} {D : ℕ} {A : Finset (Fin N)} {entry : Fin N → ℝ} {γ : ℝ → Config N} {tf : ℝ},
    Cutoff ζ → Work.Data ζ P Δ C₀ D A entry γ tf → ∀ (ℓ V B Cb : ℝ) (spatial : Prop), 0 < ℓ → 0 < V → 0 ≤ B → 0 ≤ Cb →
    ∀ (n : ℕ) (c : Fin n → Phase) (t : Fin n → ℝ), (∀ α, t α ∈ Icc 0 tf) → (∀ u z, ∑ α, wb_val wb_beta ℓ V c spatial α u z ≤ B) →
      (∀ α, ∀ u ∈ Icc 0 tf, ∀ x v, ‖fderiv ℝ (fun v => wb_val wb_beta ℓ V c spatial α u (x, v)) v‖ ≤
        Cb / V * wb_val wb_beta ℓ V c spatial α u (x, v)) →
      ∑ α, ∑ l ∈ Sparse.members A entry (t α), wb_val wb_beta ℓ V c spatial α (t α) (γ (t α) l) ≤
        B * (A.card : ℝ) + Cb * B / V * (C₀ * P.k * P.U) + ZB ζ P A entry γ tf (wb_grad (bumps wb_beta ℓ V c t spatial))

/-- The calculus of the score: `g = -log f(t₀+u, ·)`. -/
def wb_scoreStmt : Prop :=
  ∀ T pad Cf cf : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ t₀ ∈ Icc 0 T, ∀ tf U : ℝ, 0 ≤ tf → t₀ + tf < T + pad →
    0 ≤ U → U ≤ 1 → ∃ g : ℝ → Phase → ℝ, Work.Test tf g ∅ ∧
      (∀ u ∈ Icc 0 tf, ∀ x v, ‖Hg g u x v‖ + U * ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ ≤ C) ∧
      (∀ u ∈ Icc 0 tf, ∀ v x x', ‖Ag g u x v - Ag g u x' v‖ ≤ C * ‖x - x'‖) ∧
      (∀ u ∈ Ioo 0 tf, ∀ x v, ‖DHg g u x v‖ ≤ C) ∧
      (∀ u ∈ Icc 0 tf, ∀ z, wb_grad g u z = score f (t₀ + u) z)

end ChaosF.Proofs
