module
public import ChaosF.Section7.Proofs.W1HatGeometry
public import ChaosF.Section7.Proofs.W1HatBudget
public import ChaosF.Section7.OuterRestartDefs
public import ChaosF.Section6.Proofs.CurrentOffGoodAnd

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical MeasureTheory

abbrev W1HatQuery := ∀ {N : ℕ}, Pred → Restart N → Config N →
    (Fin N→Fin N→ℝ→Pos) → ℝ→ℝ→ℝ→Finset (Fin N)→Finset (Fin N)→Prop

/-- The retained-list quantified law of the exact hat_tests statement.
Q sees the reconstructed physical array and its actual translated
predictor. -/
def w1HatOn (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (χ : ℝ→ℝ)
    (a Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ) (Q : W1HatQuery) : Prop :=
  ∃ C c : ℝ,0<C ∧ 0<c ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N),
    N₀≤N→F.Setup L.I.a P Bs T pad Cf cf N→OutRestart P F L (Cl*logScale N^ml)→
    F.OffGood N L.I.a a fun Zh ξ=>
      let Z := shift Zh ξ
      let Y := w1HatY F L χ Zh Z
      ∀ S₀ : Finset (Fin N),L.I.Prices F.E false (Cl*logScale N^ml) S₀ Z→
        (∀ i,∑ l∈S₀.erase i,min 1 (L.I.Bker F.E false L.I.d (Z i) (Z l))≤Cl*logScale N^ml)→
        ∃ O : Finset (Fin N),(O.card:ℝ)≤C*logScale N^m*likelihoodScale N ∧
          ∀ S⊆S₀\O,Q F L Z Y (Ct*logScale N^mt) (C*logScale N^m) c S₀ S

/-- Purely deterministic polynomial loss. The measurable joint
witness and its two confidence bounds are preserved verbatim. -/
theorem w1_hat_raise {P : Prof} {Bs : ℕ→ℝ} {T pad Cf cf a Cl Ct : ℝ}
    {χ : ℝ→ℝ} {ml mt : ℕ} {Q V : W1HatQuery}
    (hQ : w1HatOn P Bs T pad Cf cf χ a Cl ml Ct mt Q)
    (D : ℝ) (n r n₀ : ℕ) (hD : 0≤D)
    (h : ∀ {N : ℕ},n₀≤N→∀ (F : Pred) (L : Restart N) (Z : Config N) (Y : Fin N→Fin N→ℝ→Pos)
      (Λ A B c : ℝ) (S₀ S : Finset (Fin N)),F.Setup L.I.a P Bs T pad Cf cf N→
      (∃ M,L.Ok F M)→S⊆S₀→0<A→A≤B→D*(1+A)^n*logScale N^r≤B→
      Q F L Z Y Λ A c S₀ S→V F L Z Y Λ B c S₀ S) :
    w1HatOn P Bs T pad Cf cf χ a Cl ml Ct mt V := by
  obtain ⟨A,c,hA,hc,k,N₁,hq⟩ := hQ
  let m := k+k*n+r
  let B := A+D*(1+A)^n
  have hB : 0<B := by unfold B; positivity
  refine ⟨B,c,hB,hc,m,N₁+n₀,?_⟩
  intro F N L hN hsetup hok
  obtain ⟨G,hGm,hG,Gh,hGhm,hGhb,hGin⟩ := hq F N L (by omega) hsetup hok
  refine ⟨G,hGm,?_ ,Gh,hGhm,hGhb,hGin⟩
  intro x hx
  dsimp only
  intro S₀ hprice hrow
  obtain ⟨O,hO,hret⟩ := hG x hx S₀ hprice hrow
  let u := logScale N
  have hu : 1≤u := RepulsiveChaos.StepRest.step_logScale_one_le hsetup.two
  obtain ⟨_,hAB,hpoly⟩ := w1_hat_raise_budget A D u k n r hA hD hu
  have hp : 0≤likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨O,hO.trans (mul_le_mul_of_nonneg_right hAB hp),?_⟩
  intro S hS
  exact h (by omega) F L (shift x.1 x.2) (w1HatY F L χ x.1 (shift x.1 x.2))
    _ _ _ _ S₀ S hsetup ⟨_,hok.1⟩ (fun _ hi=>(Finset.mem_sdiff.mp (hS hi)).1)
    (by change 0<A*u^k; positivity) hAB hpoly (hret S hS)

end ChaosF.Proofs
