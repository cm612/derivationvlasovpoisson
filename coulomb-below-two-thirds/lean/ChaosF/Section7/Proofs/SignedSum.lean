module

public import ChaosF.Section7.Proofs.SignedEvents
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set S6
open scoped ENNReal

attribute [local irreducible] incr Xinc shift Pred.canon

set_option maxHeartbeats 2500000 in
/-- Join the signed matching tails on the coarse list. The geometric support,
joint measurability and graph transfer are explicit deterministic inputs. -/
theorem signed_sum_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (A : ℝ) (hA : 20 ≤ A) (Cl : ℝ) (ml : ℕ)
    (hOffset : MatchingOffsetInput P hP Bs T pad Cf cf)
    (hMatchings : SignedMatchingsInput P Bs T pad Cf cf χ hP hχ (A+4) (by linarith) Cl ml)
    (hMean : ∀ C m, SignedMeanInput P Bs T pad Cf cf χ hP hχ (A+4) (by linarith) C m Cl ml)
    (hRestore : ∀ C m, SignedRestoreInput P Bs T pad Cf cf χ hP hχ (A+4) (by linarith) C m Cl ml)
    (hSupport : SignedSupportInput P Bs T pad Cf cf χ (A+4) Cl ml)
    (hMeas : SignedMeasInput P Bs T pad Cf cf χ Cl ml)
    (hCanon : SignedCanonInput P Bs T pad Cf cf A) :
    ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a : ℝ, 0 < a → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ,
      ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N →
      SignedOuter P F L (Cl*logScale N^ml) →
      F.OffGood N L.I.a a fun Zh ξ => ∃ S : Finset (Fin N),
        (Sᶜ.card:ℝ) ≤ C*logScale N^m*likelihoodScale N ∧
        S ⊆ F.canon L.I.a (shift Zh ξ) A m₁ ∧
        |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), incr F L χ Zh (shift Zh ξ) i j| ≤ tiny L c := by
  classical
  obtain ⟨m₀,hM₀⟩ := hMatchings
  refine ⟨m₀,?_⟩
  intro m₁ hm₁ a ha
  obtain ⟨C,hC,m,Nm,hm⟩ := hM₀ m₁ hm₁ a ha
  have hOffsetData := hOffset
  obtain ⟨_,_,No,ho⟩ := hOffsetData
  obtain ⟨Ns,hsup⟩ := hSupport C m
  obtain ⟨Nc,hcan⟩ := hCanon m₁
  have hX (F : Pred) (N : ℕ) (L : Restart N) (hF : F.Setup L.I.a P Bs T pad Cf cf N)
      (hL : SignedOuter P F L (Cl*logScale N^ml)) (Z : Config N)
      (n : ℕ) (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos)
      (Q : Finset (Fin n)) (e : Fin n) :
      Measurable (fun ω => Xinc F L χ Z M ξ Q ω e) := by
    let Ω := Fin n → Pos × Pos
    let f : Ω → Config N := fun ω => shift Z (freeze M Q e (glue M ξ ω))
    let g : Config N × Config N → ℝ := fun p => incr F L χ p.1 p.2 (M e).1 (M e).2
    have hf : Measurable f := measurable_frozen_shift M Z ξ Q e
    have hpair : Measurable (fun ω : Ω => (Z,f ω)) :=
      (measurable_const : Measurable (fun _ : Ω => Z)).prodMk hf
    have hg : Measurable g := hMeas F N L hF hL (M e).1 (M e).2
    unfold Xinc
    exact hg.comp hpair
  obtain ⟨Nt,ht⟩ := signed_matching_proof P hP Bs T pad Cf cf χ hχ (A+4) (by linarith) C m Cl ml
    (a+1) (by linarith) hOffset (hMean C m) (hRestore C m) hX
  obtain ⟨Nq,hq⟩ := RepulsiveChaos.polylog_le_rpow 0.000014 (53*C) (by norm_num) m (by positivity)
  obtain ⟨Nr,hr⟩ := RepulsiveChaos.polylog_le_rpow 0.100315 C (by norm_num) m hC.le
  let N₀ := max (max Nm No) (max (max Ns Nc) (max (max Nt Nq) Nr))
  refine ⟨C,0.00001,hC,by norm_num,m,N₀,?_⟩
  intro F N L hN hF hL
  dsimp [N₀] at hN
  let s := L.I.a
  let B := likelihoodScale N*L.I.h
  let b := B*(53*(N:ℝ)^(-0.000024:ℝ))
  have hx : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := hF.two; omega)
  have hH : 0 < L.I.h := by rw [hL.2.1.1]; simp only [sch1,powScale]; positivity
  have hB : 0 < B := by unfold B likelihoodScale; positivity
  have hwin : Icc F.α F.θ ⊆ paddedWindow F.E.T pad := by
    have hpad := hF.env.data.pad_pos
    intro t ht
    exact ⟨by linarith [ht.1,hF.ok.start], by linarith [ht.2,hF.ok.stop]⟩
  let G := signedGoodEvent F L χ A m₁ C m 0.00001
  have hG : MeasurableSet G :=
    signedGoodEvent_measurable F L χ A m₁ C m 0.00001 hF.env hF.mem hwin (hMeas F N L hF hL)
  obtain ⟨Gh,hGh,hGh'⟩ := hm F N L (by omega) hF hL
  refine ⟨G,hG,fun p hp => hp.2,Gh,hGh.1,by simpa using hGh.2,?_⟩
  intro Z hZ
  obtain ⟨S,hS,hCo,K,hK,n,M,hMatch,hCover⟩ := hGh' Z hZ
  have hKw : (K:ℝ)*b ≤ tiny L 0.00001 := calc
    _ ≤ (C*logScale N^m)*b := mul_le_mul_of_nonneg_right hK (by unfold b; positivity)
    _ = B*((53*C*logScale N^m)*(N:ℝ)^(-0.000024:ℝ)) := by unfold b; ring
    _ ≤ B*((N:ℝ)^(0.000014:ℝ)*(N:ℝ)^(-0.000024:ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hq N (by omega)) (by positivity)) hB.le
    _ = _ := by rw [←Real.rpow_add hx,tiny]; unfold B; norm_num; ring
  have hKp : (K:ℝ)*Real.exp (-(a+1)*likelihoodScale N) ≤ Real.exp (-a*likelihoodScale N) := by
    have hp : (K:ℝ) ≤ Real.exp (likelihoodScale N) := by
      have h' : C*logScale N^m ≤ likelihoodScale N := by
        rw [likelihoodScale, show (100315:ℝ)*eta = 0.100315 by norm_num [eta]]
        exact hr N (by omega)
      exact (hK.trans h').trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    calc
      _ ≤ Real.exp (likelihoodScale N)*Real.exp (-(a+1)*likelihoodScale N) :=
        mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
      _ = _ := by rw [←Real.exp_add]; congr 1; ring
  have hoff := (ho F N s (by omega) hF).2
  refine signed_event_given_marks F L χ A m₁ C m 0.00001 a b Z S M
    hCo.missing hMatch hCover (fun i => hoff.1 (Z i)) (fun i => hoff.2.1 (Z i)) ?_
    (fun i j ξ => signed_incr_reverse hF.ok L χ Z (shift Z ξ) i j)
    (hsup F N L (by omega) hF hL Z S hCo) (fun ξ hξ => hS.trans (hcan F N s (by omega) hF Z ξ hξ))
    (fun k => ht F N L (by omega) hF hL Z S hCo (n k) (M k) (hMatch k)) hKw hKp
  intro i j
  let Ω := Fin N → Pos
  have hZ : Measurable (fun _ : Ω => Z) := measurable_const
  have hs₁ : Measurable (fun ξ : Ω => shift Z ξ) :=
    (shift_joint_measurable N).comp (hZ.prodMk (measurable_id : Measurable (id : Ω → Ω)))
  have hpair : Measurable (fun ξ : Ω => (Z,shift Z ξ)) := hZ.prodMk hs₁
  exact (hMeas F N L hF hL i j).comp hpair

end ChaosF.S7
