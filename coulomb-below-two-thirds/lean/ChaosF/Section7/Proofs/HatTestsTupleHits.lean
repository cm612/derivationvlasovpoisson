module

public import ChaosF.Section7.Proofs.HatTestsFixedHits
public import ChaosF.Section7.Proofs.HatTestsBranch

/-! # The exact gate on a finite disjoint family of fine pairs -/

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7 Classical
open scoped ENNReal

set_option maxHeartbeats 700000 in
theorem hat_tests_tuple_hits (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (P : Prof) (Bs : ℕ → ℝ) (T pad cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
      {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
      (hτ : 0 < scTau N) (hτs : scTau N ≤ min 1 (pad/2))
      (hR : 0 < scRf N) (hRτ : scRf N ≤ scTau N)
      (hsmall : 2*K*scTau N*T0 L ≤ scRf N)
      (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (hgeom : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
      (Zh : Config N) (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (ξ : Fin N → Pos)
      (r : ℝ) (hr : 0 < r) (hrR : 2*r ≤ scRf N/2)
      (hd : 2*Cf*scTau N ≤ scBf N/8)
      (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hRbf : 16*scRf N ≤ scBf N)
      (hfast : ∀ e, scBf N/4 ≤ spd F L false Zh (M e).1 (M e).2)
      (eligible : Fin n → Prop)
      (he : ∀ e η, (∀ k, ‖η k‖ ≤ 1) →
        F.mult L.I.a (shift Zh η) (M e).1 (M e).2 ≠ 0 → eligible e)
      (hrow : ∀ e, eligible e → let i := (M e).1; let j := (M e).2
        (4320*max 0 (Bs 1)) *
          (∑ k ∈ (Finset.univ.erase i).erase j,
            (F.Bw L.I.a Zh (Icc L.I.b L.T') i k+F.Bw L.I.a Zh (Icc L.I.b L.T') j k)) ≤ 1/4)
      (hQ : ∀ e, eligible e → ∀ η : Fin N → Pos, (∀ i, ‖η i‖ ≤ 1) →
        ∀ t ∈ Icc L.I.b L.T', ‖Qhat F L χ Zh (shift Zh η) (M e).1 (M e).2 t‖ ≤ scRf N/2 ∧
          ‖deriv (Qhat F L χ Zh (shift Zh η) (M e).1 (M e).2) t‖ ≤
            spd F L false Zh (M e).1 (M e).2)
      (g : Fin n → Pos → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
      (hp : ∀ i, IsProbabilityMeasure (volume.withDensity (g i)))
      (ν : Fin n → Measure Pos) [∀ i, IsProbabilityMeasure (ν i)]
      (B : ℝ) (hB : 0 ≤ B) (hgB : ∀ i x, g i x ≤ ENNReal.ofReal B) (hu : ∀ i x, 1 < ‖x‖ → g i x = 0),
      let Z := fun ω => shift Zh (glue M ξ ω)
      (Measure.pi fun i => (volume.withDensity (g i)).prod (ν i))
        {ω | ∀ e, Fine F L false (Z ω) (fun i j t => ypos F L false (Z ω) i j t +
          if F.mult L.I.a (Z ω) i j = 0 then 0 else Qhat F L χ Zh (Z ω) i j t)
          1 r (Icc L.I.b L.T') (M e).1 (M e).2} ≤
        ENNReal.ofReal ((1024*B*(volume (ball (0:Pos) 1)).toReal*1001) * (r/scRf N)^2)^n := by
  classical
  obtain ⟨K,hK,H⟩ := hat_tests_fixed_branch_hits Cf hCf
  refine ⟨K,hK,?_⟩
  intro F N n L χ P Bs T pad cf h Λ hL hOut hτ hτs hR hRτ hsmall hexp hgeom
    Zh M hM ξ r hr hrR hd hs hRbf hfast eligible he hrow hQ g hg hp ν _ B hB hgB hu Z
  let p : Fin n → Prop := fun _ => True
  let C := ENNReal.ofReal ((512*B*(volume (ball (0:Pos) 1)).toReal*1001) * (r/scRf N)^2)
  let μ := Measure.pi fun i => (volume.withDensity (g i)).prod (ν i)
  let gate (e : Fin n) (ω : Fin n → Pos × Pos) : Bool :=
    if F.mult L.I.a (Z ω) (M e).1 (M e).2 = 0 then false else true
  let visit (e : Fin n) (b : Bool) (ω : Fin n → Pos × Pos) : Prop :=
    scBf N/2 ≤ spd F L false (Z ω) (M e).1 (M e).2 ∧ ∃ t ∈ Icc L.I.b L.T',
      ‖ypos F L false (Z ω) (M e).1 (M e).2 t +
        (if b then Qhat F L χ Zh (Z ω) (M e).1 (M e).2 t else 0)‖ ≤ r
  have hgate (e : Fin n) (ω : Fin n → Pos × Pos) (hg : gate e ω = true) : eligible e := by
    apply he e (glue M ξ ω) (probe_glue_unit M ξ ω)
    intro hb
    change F.mult L.I.a (Z ω) (M e).1 (M e).2 = 0 at hb
    simp [gate,hb] at hg
  have hb (b : Fin n → Bool) (hb : ∀ e, b e = true → eligible e) :
      μ {ω | ∀ e, visit e (b e) ω} ≤ C^n := by
    have H' := H L χ P Bs T pad cf h hL hOut hτ hτs hR hRτ hsmall hexp hgeom Zh M hM ξ
      p (fun _ => r) (fun _ => hr) (fun _ => hrR) hd hs hRbf (fun e => hfast e.1)
      (fun e => b e.1) (fun e he => hrow e.1 (hb e.1 he)) (fun e he => hQ e.1 (hb e.1 he))
      g hg hp ν B hB hgB hu
    have hset : {ω | ∀ e : {e // p e}, visit e.1 (b e.1) ω} =
        {ω | ∀ e, visit e (b e) ω} := by
      ext ω
      exact ⟨fun hw e => hw ⟨e,trivial⟩, fun hw e => hw e.1⟩
    change μ {ω | ∀ e : {e // p e}, visit e.1 (b e.1) ω} ≤ ∏ _ : {e // p e}, C at H'
    rw [hset,Finset.prod_const,Finset.card_univ,Fintype.card_subtype_true,Fintype.card_fin] at H'
    exact H'
  have hsub : {ω | ∀ e, Fine F L false (Z ω) (fun i j t => ypos F L false (Z ω) i j t +
        if F.mult L.I.a (Z ω) i j = 0 then 0 else Qhat F L χ Zh (Z ω) i j t)
        1 r (Icc L.I.b L.T') (M e).1 (M e).2} ⊆ {ω | ∀ e, visit e (gate e ω) ω} := by
    intro ω hω e
    obtain ⟨_,hv,t,ht,hy⟩ := hω e
    refine ⟨hv,t,ht,?_⟩
    by_cases hm : F.mult L.I.a (Z ω) (M e).1 (M e).2 = 0 <;> simpa [gate,hm] using hy
  refine ((measure_mono hsub).trans (hat_tests_branch_measure μ gate eligible hgate visit _ hb)).trans_eq ?_
  rw [← mul_pow]
  congr 1
  unfold C
  simp only [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

end ChaosF.Proofs
