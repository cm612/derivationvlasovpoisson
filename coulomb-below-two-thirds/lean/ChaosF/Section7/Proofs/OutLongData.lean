module

public import ChaosF.Section7.OuterDefs
public import ChaosF.Section4.Proofs.InlB

/-! # Tests at one endpoint of a longer step -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset Classical S7

/-- Bounds for every sublist of the good launch set. The bound at the larger
cutoff has a constant independent of the logarithmic losses. -/
structure out_LongOn {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (b : Bool)
    (z : Config N) (B Λ : ℝ) (S : Finset (Fin N)) : Prop where
  small : SmallTests E I b Λ S z
  prices : I.Prices E b Λ S z
  cap : ∀ i, ∑ l ∈ S.erase i, min 1 (I.Bker E b I.d (z i) (z l)) ≤ Λ
  ext : ExteriorImpulseBounds Λ I.h I.d (I.from' b) (I.to' b)
    (fun u i => outRow (outForce χ E.ζ (E.ε N) I.d) E.f u (fun j => I.path E b u (z j)) univ i)
  sharp : ∀ i ∈ S, ∀ t ∈ Icc I.a I.b, ‖impulseVec I.h (I.from' b) t
    (fun u => outRow (outForce χ E.ζ (E.ε N) I.d) E.f u (fun j => I.path E b u (z j)) univ i)‖ ≤
      Λ * (I.h * a0 I.d N)
  centred : ∀ u ∈ Icc I.a I.b, ∀ i, let r₀ := scD N * likelihoodScale N ^ (1 / 3 : ℝ)
    ‖∑ k ∈ univ.erase i, charge N • outForce χ E.ζ (E.ε N) r₀
      ((I.path E b u (z i)).1 - (I.path E b u (z k)).1) - ChaosF.E E.f u (I.path E b u (z i)).1‖ ≤ B * r₀
  far : I.h = sch1 N → ∀ i ∈ S,
    (∀ k, k ∉ S → ∀ u ∈ Icc I.a I.b,
      I.h ≤ ‖(I.path E b u (z i)).1 - (I.path E b u (z k)).1‖) →
      ∀ t ∈ Icc I.a I.b, ‖farImp E I χ (scD N) b z t i‖ ≤ Λ * (I.h * scD N)
  gap : I.h = sch1 N → ∀ i ∈ S, ∀ l ∈ S, i ≠ l → ∀ y, scrr N ≤ y →
    I.pr E b (z i) (z l) ≤ y → scZ0 N ≤ y * max (y / I.h) ‖(z i).2 - (z l).2‖
  capr : I.h = sch1 N → ∀ i ∈ S, ∑ l ∈ S.erase i, (min 1 (I.Bker E b (scrr N) (z i) (z l)) +
    min 1 (I.Bker E b (scrr N) (z l) (z i))) ≤ Λ

def out_LongData {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (b : Bool)
    (z : Config N) (B Λ : ℝ) : Prop :=
  ∃ D : Finset (Fin N), (D.card : ℝ) ≤ 5 * Λ * (likelihoodScale N * (I.h / scH N)) ∧
    ∀ S ⊆ Dᶜ, out_LongOn I E χ b z B Λ S

theorem out_long_data_same {N : ℕ} (I I' : Step N) (E : Env) (χ : ℝ → ℝ) (b : Bool)
    (z : Config N) (B Λ : ℝ) (ha : I.a=I'.a) (hb : I.b=I'.b) (hh : I.h=I'.h) (hd : I.d=I'.d)
    (h : out_LongData I E χ b z B Λ) : out_LongData I' E χ b z B Λ := by
  cases I with | mk a t h₀ d J P =>
    cases I' with | mk a' t' h' d' J' P' =>
      dsimp only at ha hb hh hd
      subst a' t' h' d'
      obtain ⟨D,hD,H⟩ := h
      refine ⟨D,hD,fun S hS => ?_⟩
      obtain ⟨s,p,c,e,u,w,f,g,r⟩ := H S hS
      exact ⟨⟨s.ball,s.slow,s.third,s.degree⟩,
        ⟨p.speed,p.degree,p.sum₁,p.sum₂,p.max₁,p.max₂,p.max₃⟩,c,e,u,w,f,g,r⟩

end ChaosF.Proofs
