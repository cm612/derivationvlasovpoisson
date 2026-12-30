module

public import ChaosF.Section7.Proofs.ArrHatPartnerHits
public import ChaosF.Section7.Proofs.ArrHatBranches

/-! # Simultaneous translated visits with the actual multipliers on a short interval -/

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7
open scoped ENNReal

set_option maxHeartbeats 700000 in
theorem arr_hat_partner_short_hits (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (P : Prof) (Bs : ℕ → ℝ) (T pad cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
      {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
      (hτ : 0 < scTau N) (hτs : scTau N ≤ min 1 (pad/2))
      (hR : 0 < scRf N) (hRτ : scRf N ≤ scTau N)
      (hsmall : 2*K*scTau N*T0 L ≤ scRf N)
      (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (hgeom : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
      (Zh : Config N) (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (ξ : Fin N → Pos)
      (r b' ρ u D : ℝ) (hbb' : L.I.b ≤ b') (hb'T : b' ≤ L.T')
      (hρ : 0 < ρ) (hu0 : 0 < u) (hD : 0 ≤ D) (hrρ : r ≤ ρ)
      (hspan : (b' - L.I.b) * u ≤ D * ρ)
      (hsp : ∀ e, spd F L false Zh (M e).1 (M e).2 ≤ u)
      (hr : 0 < r) (hrR : 2*r ≤ scRf N/2)
      (hd : 2*Cf*scTau N ≤ scBf N/8)
      (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hRbf : 16*scRf N ≤ scBf N)
      (hfast : ∀ e, scBf N/4 ≤ spd F L false Zh (M e).1 (M e).2)
      (hrow : ∀ e, let i := (M e).1; let j := (M e).2
        (∃ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) ∧ F.mult L.I.a (shift Zh η) i j ≠ 0) →
        (4320*max 0 (Bs 1)) *
          (∑ k ∈ (Finset.univ.erase i).erase j,
            (F.Bw L.I.a Zh (Icc L.I.b L.T') i k+F.Bw L.I.a Zh (Icc L.I.b L.T') j k)) ≤ 1/4)
      (hQ : ∀ e, let i := (M e).1; let j := (M e).2
        (∃ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) ∧ F.mult L.I.a (shift Zh η) i j ≠ 0) →
        ∀ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) → ∀ t ∈ Icc L.I.b L.T',
          ‖Qhat F L χ Zh (shift Zh η) i j t‖ ≤ scRf N/2 ∧
          ‖deriv (Qhat F L χ Zh (shift Zh η) i j) t‖ ≤ spd F L false Zh i j)
      (g : Fin n → Pos → ℝ≥0∞) (hg : ∀ e, Measurable (g e))
      (hp : ∀ e, IsProbabilityMeasure (volume.withDensity (g e)))
      (ν : Fin n → Measure Pos) [∀ e, IsProbabilityMeasure (ν e)]
      (B : ℝ) (hB : 0 ≤ B) (hgB : ∀ e x, g e x ≤ ENNReal.ofReal B)
      (hu : ∀ e x, 1 < ‖x‖ → g e x = 0),
      let Z := fun ω => shift Zh (glue M ξ ω)
      (Measure.pi fun e => (volume.withDensity (g e)).prod (ν e))
        {ω | ∀ e, Fine F L false (Z ω) (arr_hat_y F L χ Zh (Z ω))
          1 r (Icc L.I.b b') (M e).1 (M e).2} ≤
        (2*ENNReal.ofReal ((512*B*(volume (ball (0:Pos) 1)).toReal) * (5*D+1) * (ρ/scRf N) * (r/scRf N)^2))^n := by
  classical
  obtain ⟨K,hK,hfix⟩ := arr_hat_partner_short_branch_hits Cf hCf
  refine ⟨K,hK,?_⟩
  intro F N n L χ P Bs T pad cf h Λ hL hOut hτ hτs hR hRτ hsmall hexp hgeom
    Zh M hM ξ r b' ρ u D hbb' hb'T hρ hu0 hD hrρ hspan hsp hr hrR hd hs hRbf hfast hrow hQ g hg hp ν _ B hB hgB hu Z
  let p : Fin n → Prop := fun _ => True
  let A (e : Fin n) (c : Bool) (ω : Fin n → Pos × Pos) :=
    let i := (M e).1
    let j := (M e).2
    scBf N/2 ≤ spd F L false (Z ω) i j ∧ ∃ t ∈ Icc L.I.b b',
      ‖ypos F L false (Z ω) i j t + (if c then Qhat F L χ Zh (Z ω) i j t else 0)‖ ≤ r
  let Q (e : Fin n) := ∃ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) ∧
    F.mult L.I.a (shift Zh η) (M e).1 (M e).2 ≠ 0
  let C := ENNReal.ofReal ((512*B*(volume (ball (0:Pos) 1)).toReal) * (5*D+1) * (ρ/scRf N) * (r/scRf N)^2)
  refine (arr_hat_branches _ _ A Q C ?_ ?_).trans_eq (by rw [Fintype.card_fin])
  · intro ω hω e
    obtain ⟨_,hf,t,ht,hy⟩ := hω e
    by_cases hm : F.mult L.I.a (Z ω) (M e).1 (M e).2 = 0
    · exact Or.inl ⟨hf,t,ht,by simpa [arr_hat_y,hm] using hy⟩
    · exact Or.inr ⟨⟨glue M ξ ω,probe_glue_unit M ξ ω,hm⟩,hf,t,ht,by simpa [arr_hat_y,hm] using hy⟩
  intro b hb
  have H := hfix L χ P Bs T pad cf h hL hOut hτ hτs hR hRτ hsmall hexp hgeom
    Zh M hM ξ p (fun _ => r) b' ρ u D hbb' hb'T hρ hu0 hD (fun _ => hrρ) hspan (fun e => hsp e) (fun _ => hr) (fun _ => hrR) hd hs hRbf (fun e => hfast e)
    (fun e => b e) (fun e he => hrow e (hb e he)) (fun e he => hQ e (hb e he))
    g hg hp ν B hB hgB hu
  refine le_trans (measure_mono ?_) (H.trans_eq ?_)
  · intro ω hω e
    exact hω e.val
  rw [Finset.prod_const, Finset.card_univ]
  simp only [p,Fintype.card_subtype_true,C]

end ChaosF.Proofs
