module

public import ChaosF.Section7.Proofs.PthInnerTransfer
public import ChaosF.Section7.Proofs.PthInnerGain
public import ChaosF.Section7.Proofs.ErrLeDvv

/-! # Inner comparison from propagation and the suffix estimate -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem pth_suffix_inner (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ)
    (hprop : AlongPath P Bs T pad Cf cf χ fun F L Z U κ K c' Λ₂ c _ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun back _ i j => L.Ltime * ∑ k ∈ (S.erase i).erase j,
      (Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) i k * (dvv F L Z i + dvv F L Z k) + Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) j k * (dvv F L Z j + dvv F L Z k)))
    (hcomp : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U κ K c' Λ₂ c _ S => ∀ Λ₃ c₃ : ℝ, c₃ ≤ c → Λ₂ ≤ Λ₃ →
    SmallUpTo F L Z U κ K c' Λ₃ c₃ S (fun back _ i j => L.ℓ ^ 2 / scTau N * ∑ k ∈ (S.erase i).erase j,
      (Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') i k * (err F L Z U i + err F L Z U k) + Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') j k * (err F L Z U j + err F L Z U k))) →
    ∑ i ∈ S, ∑ j ∈ S.erase i, |mu F L Z false i j * mk F L Z false i j * pairWork F L Z U false i j - mu F L Z true i j * mk F L Z true i j * pairWork F L Z U true i j| ≤
      Λ₂ * Λ₃ * (L.I.P * sStar2 F.E N + tiny L c₃)) :
    AlongPath P Bs T pad Cf cf χ fun {N} F L Z U _ _ _ Λ₂ c _ S => L.InnerL → (∀ i t, U i t = 0) →
    ∑ i ∈ S, ∑ j ∈ S.erase i, |mu F L Z false i j * mk F L Z false i j * pairWork F L Z U false i j - mu F L Z true i j * mk F L Z true i j * pairWork F L Z U true i j| ≤
      Λ₂ * (L.I.P * sStar2 F.E N) + tiny L c := by
  intro c₀ Cl ml m₁ hc₀
  obtain ⟨Ka,ca,hca,ha⟩ := hcomp c₀ Cl ml m₁ hc₀
  obtain ⟨Kb,cb,hcb,hb⟩ := hprop c₀ Cl ml m₁ hc₀
  obtain ⟨E,hE,e,Ne,he⟩ := err_le_dvv_proof P Bs T pad Cf cf χ hP hχ c₀ Cl ml m₁ hc₀
  refine ⟨max Ka Kb,min ca cb,lt_min hca hcb,?_⟩
  intro K hK c' hc'
  obtain ⟨κa,Ca,ma,ha'⟩ := ha K ((le_max_left _ _).trans hK) c'
    ⟨hc'.1,hc'.2.trans (min_le_left _ _)⟩
  obtain ⟨κb,Cb,mb,hb'⟩ := hb K ((le_max_right _ _).trans hK) c'
    ⟨hc'.1,hc'.2.trans (min_le_right _ _)⟩
  refine ⟨max κa κb,max Ca Cb,max ma mb,?_⟩
  intro κ hκ Ct hCt mt hmt c₁ C₁ m₂ hc₁
  obtain ⟨A,u,hA,hu,a,Na,hA'⟩ := ha' κ ((le_max_left _ _).trans hκ)
    Ct ((le_max_left _ _).trans hCt) mt ((le_max_left _ _).trans hmt) c₁ C₁ m₂ hc₁
  obtain ⟨B,v,hB,hv,b,Nb,hB'⟩ := hb' κ ((le_max_right _ _).trans hκ)
    Ct ((le_max_right _ _).trans hCt) mt ((le_max_right _ _).trans hmt) c₁ C₁ m₂ hc₁
  let d := min u (v/2)
  have hd : 0 < d := lt_min hu (half_pos hv)
  obtain ⟨Nm,hm⟩ := pth_inner_absorb E e hv
  obtain ⟨Nf,hf⟩ := pth_inner_absorb (A*(A+B)) (a+(a+b)) hd
  refine ⟨A*(A+B),d/2,by positivity,half_pos hd,a+(a+b),
    max (max 2 Ne) (max (max Na Nb) (max Nm Nf)),?_⟩
  intro F N L Z U S₀ S hN hsetup hdata hi hU
  have hn : 2 ≤ N := by omega
  have hh : 0 ≤ L.I.h := hi.1.symm ▸
    (show 0 ≤ scH N from Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hP₀ : 0 ≤ L.I.P := (show 0 ≤ likelihoodScale N from
    Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hdata.ok.allow.1
  have hl : 0 ≤ logScale N := zero_le_one.trans (st_logScale_one hn)
  have hα : F.α ≤ L.I.b := hdata.ok.start.trans hdata.ok.order
  have herr := he F N L Z U S₀ S κ c₁ (Ct * logScale N ^ mt) (C₁ * logScale N ^ m₂)
    hc₁ (by omega) hsetup hdata hi hU
  have hsmall := hB' F N L Z U S₀ S (by omega) hsetup hdata
  let M := A * logScale N ^ a + B * logScale N ^ b
  have hsmall' := pth_inner_transfer F L Z U S κ K c' (B * logScale N ^ b) M v d
    (E * logScale N ^ e) hn hi hP₀ (le_add_of_nonneg_left (by positivity))
    ((min_le_right u (v/2)).trans (by linarith)) (by positivity)
    (hm N (by omega) hn L hh d (min_le_right _ _)) herr
    (fun back i k => by
      have h := pth_inner_tw F L _ (Z (L.I.from' back)) P Bs T pad Cf cf hn (hsetup back) hP
        hα hdata.ok.stop i k
      exact ⟨h.1,h.2.1⟩) hsmall
  have hc := hA' F N L Z U S₀ S (by omega) hsetup hdata M d (min_le_left _ _)
    (le_add_of_nonneg_right (by positivity)) hsmall'
  have hp := pth_inner_product hA hB a b hn
  have ht : 0 ≤ tiny L d := by unfold tiny likelihoodScale; positivity
  have hs : 0 ≤ sStar2 F.E N := by unfold sStar2 charge Env.ε coreRadius; positivity
  rw [mul_add (A * logScale N ^ a * M)] at hc
  exact hc.trans (add_le_add (mul_le_mul_of_nonneg_right hp (mul_nonneg hP₀ hs))
    ((mul_le_mul_of_nonneg_right hp ht).trans (hf N (by omega) hn L hh _ le_rfl)))

end ChaosF.Proofs
