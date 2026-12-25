module

public import ChaosF.Section7.Proofs.SignedIncrRestoreActive
public import ChaosF.Section7.Proofs.SignedIncrRestoreScales
public import ChaosF.Section7.Proofs.SignedIncrRestoreFinish
public import ChaosF.Section7.Proofs.SignedIncrRestoreFrozenMeas

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal NNReal

attribute [local irreducible] incr shift

set_option maxHeartbeats 795000 in
theorem incr_restore_proof (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ) (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) (Cl : ℝ) (ml : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ m' N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl * logScale N ^ ml) → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse L.I.a Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), SignMatch F L χ A (C * logScale N ^ m) Zh S M → ∀ ξ : Fin N → Pos, let X := Xinc F L χ Zh M ξ
        let w := fun e d => C' * logScale N ^ m' * (charge N / scRf N ^ 2 * (gz 2 N * cpair F L χ Zh M e d + scRf N / F.E.ε N * ((dpair F L χ Zh M e - cpair F L χ Zh M e d) * bpair F L.I.a Zh M e d)))
        (∀ C₁ C₂ : Finset (Fin n), C₁ ⊆ C₂ → ∀ e ∈ C₁, ∀ ω : Fin n → Pos × Pos,
          ∫ x, |X C₁ (Function.update ω e x) e - X C₂ (Function.update ω e x) e| ∂(F.pairLaw L.I.a Zh M e) ≤ ∑ d ∈ C₂.erase e, w e d) ∧
        ∀ (κ : Fin n → ℕ) (S₁ : Finset (Fin n)), ∫ ω, ∏ e ∈ S₁, |X {e} ω e - X (Finset.univ.filter fun d => κ d = κ e) ω e| ∂(Measure.pi (F.pairLaw L.I.a Zh M)) ≤
          ∏ e ∈ S₁, ∑ d ∈ (Finset.univ.filter fun d => κ d = κ e).erase e, w e d := by
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,1,2,fun F N L _ h => (hCf h.env.data.C_pos).elim⟩
  by_cases hpad : 0<pad
  swap
  · exact ⟨1,one_pos,1,2,fun F N L _ h => (hpad h.env.data.pad_pos).elim⟩
  obtain ⟨_,B₀,_,hB₀,Nd,hDens⟩ := signed_incr_offset_density P hP Bs T pad Cf cf
  obtain ⟨K,C',hK,hC',hActive⟩ := signed_restore_active P hP Bs Cf B₀ hCf hB₀
  obtain ⟨Nk,hks⟩ := signed_incr_suffix_scales K 0
  obtain ⟨Ns,hs⟩ := signed_restore_small_offset_scales Cf pad hpad Bs
  obtain ⟨Na,ha⟩ := signed_incr_absolute_scales
  obtain ⟨Ne,he⟩ := cap_scales Cf
  let J := 4320*max 0 (Bs 1)
  have hJ : 0 ≤ J := by unfold J; positivity
  let D := 1/(4*(1+J))
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨Nb,hbs⟩ := signed_restore_budget_small C D m hD
  refine ⟨C',hC',1,max Nd (max Nk (max Ns (max Na (max Ne Nb)))),?_⟩
  intro F N L hN h hO Zh S hS n M hM ξ
  classical
  let s := L.I.a
  let Λ := C*logScale N^m
  let R := scRf N
  let ε := F.E.ε N
  let lg := logScale N
  let w e d := C'*lg*(charge N/R^2*(gz 2 N*cpair F L χ Zh M e d+
    R/ε*((dpair F L χ Zh M e-cpair F L χ Zh M e d)*bpair F s Zh M e d)))
  have hP' : F.P.Ok := h.prof.symm ▸ hP
  have hlg : 0 ≤ lg := zero_le_one.trans (RepulsiveChaos.StepRest.step_logScale_one_le h.two)
  have hg (e d : Fin n) (hed : e ≠ d) : 0 ≤ w e d := by
    exact mul_nonneg (mul_nonneg hC'.le hlg) (mul_nonneg (by unfold charge R; positivity)
      (signed_restore_price_nonneg L χ Zh M hM.matching e d hed))
  obtain ⟨hτs,hb₁,hspace,hexp,hgeom,hvel⟩ := hs N (by omega) h.two
  obtain ⟨hRτ,hΓ,hf,hy,hu,hVU,hρ⟩ := ha N (by omega) h.two
  obtain ⟨hε,_,hR,hτ,hb,hερ,_,_,_⟩ := he N (by omega) F.E.β h.env.beta
  obtain ⟨hg₁,hgE⟩ := signed_restore_gz_absorb N h.two F.E.β h.env.beta
  have hsmall : K*(scTau N*T0 L) ≤ scRf N/16 := by
    simpa only [pow_zero,mul_one] using (hks N (by omega) L hO.2.1).1
  have hbs' : 250000/gz 2 N*Λ ≤ D := hbs N (by omega) h.two
  have hbudget : 250000/gz 2 N*Λ ≤ 1 := hbs'.trans (by
    unfold D; rw [div_le_iff₀ (by positivity)]; nlinarith)
  have hbudget' : J*(250000/gz 2 N*Λ) ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_left hbs' hJ).trans ?_
    unfold D
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    linarith
  let g (e : Fin n) (x : Pos) := ENNReal.ofReal (F.offDens N s (Zh (M e).1) x)
  let μ₀ (e : Fin n) := F.offLaw N s (Zh (M e).1)
  let ν₀ (e : Fin n) := F.offLaw N s (Zh (M e).2)
  have ho (z : Phase) := hDens (by omega) h z
  have hp (e : Fin n) : IsProbabilityMeasure (volume.withDensity (g e)) := (ho (Zh (M e).1)).1
  have hg' (e : Fin n) : Measurable (g e) := (ho (Zh (M e).1)).2.1.ennreal_ofReal
  have hgB (e : Fin n) (x : Pos) : g e x ≤ ENNReal.ofReal B₀ :=
    ENNReal.ofReal_le_ofReal ((ho (Zh (M e).1)).2.2.1 x).2
  have hgS (e : Fin n) (x : Pos) (hx : 1<‖x‖) : g e x=0 := by
    unfold g
    rw [(ho (Zh (M e).1)).2.2.2.1 x hx,ENNReal.ofReal_zero]
  letI : ∀ e, IsProbabilityMeasure (μ₀ e) := hp
  letI : ∀ e, IsProbabilityMeasure (ν₀ e) := fun e => (ho (Zh (M e).2)).1
  have hgen (S₁ : Finset (Fin n)) (C₁ C₂ : Fin n → Finset (Fin n)) (hC : ∀ e∈S₁,C₁ e ⊆ C₂ e)
      (μ ν : Fin n → Measure Pos) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
      (hμ : ∀ e∈S₁, μ e=volume.withDensity (g e)) :
      (∫ ω, ∏ e ∈ S₁, |Xinc F L χ Zh M ξ (C₁ e) ω e-Xinc F L χ Zh M ξ (C₂ e) ω e|
        ∂(Measure.pi fun i => (μ i).prod (ν i))) ≤
        ∏ e ∈ S₁, ∑ d ∈ ((C₂ e \ C₁ e).erase e), w e d := by
    by_cases hw : ∀ e∈S₁, ∃ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) ∧
      0 < F.mult s (shift Zh η) (M e).1 (M e).2
    · exact hActive L χ T pad cf h (Λ:=Λ) hO.1 hO.2.1 hτ hτs hR hRτ hsmall hexp hgeom hΓ hf hy hu hVU hb hb₁
        hspace hvel hε hερ hρ hg₁ hgE hbudget hbudget' A (by linarith) Zh S hS M hM ξ S₁ hw C₁ C₂ hC
        g hg' hp μ ν hμ hgB hgS
    · obtain ⟨e,hN⟩ := not_forall.mp hw
      have heS : e∈S₁ := by by_contra hh; exact hN (fun hr => (hh hr).elim)
      have hNo := fun hh => hN (fun _ => hh)
      have hz (ω : Fin n → Pos × Pos) :
          (∏ d ∈ S₁, |Xinc F L χ Zh M ξ (C₁ d) ω d-Xinc F L χ Zh M ξ (C₂ d) ω d|)=0 := by
        refine Finset.prod_eq_zero heS ?_
        rw [signed_restore_zero_of_no_gate L χ Zh M hP' e hNo ξ (C₁ e) ω,
          signed_restore_zero_of_no_gate L χ Zh M hP' e hNo ξ (C₂ e) ω,sub_self,abs_zero]
      simp only [hz,integral_zero]
      exact Finset.prod_nonneg fun e _ => Finset.sum_nonneg fun d hd => hg e d (Finset.ne_of_mem_erase hd).symm
  dsimp only
  simp only [pow_one]
  exact signed_restore_finish L χ Zh M ξ w hg
    (signed_restore_frozen_measurable P Bs T pad Cf cf χ hP hχ F L h hO.1 Zh M ξ)
    μ₀ ν₀ (fun _ => rfl) hgen

end ChaosF.S7
