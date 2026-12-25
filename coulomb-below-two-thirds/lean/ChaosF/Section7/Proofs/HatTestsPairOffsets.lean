module

public import ChaosF.Section7.Proofs.HatTestsFixedHits

/-! # Actual multiplier-gated one-pair estimate in the two offsets -/

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7
open scoped ENNReal

set_option maxHeartbeats 700000 in
theorem hat_tests_pair_offsets (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (P : Prof) (Bs : ℕ → ℝ) (T pad cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
      {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
      (hτ : 0 < scTau N) (hτs : scTau N ≤ min 1 (pad/2))
      (hR : 0 < scRf N) (hRτ : scRf N ≤ scTau N)
      (hsmall : 2*K*scTau N*T0 L ≤ scRf N)
      (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (hgeom : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
      (Zh : Config N) (i j : Fin N) (hij : i ≠ j) (ξ : Fin N → Pos)
      (r : ℝ) (hr : 0 < r) (hrR : 2*r ≤ scRf N/2)
      (hd : 2*Cf*scTau N ≤ scBf N/8)
      (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hRbf : 16*scRf N ≤ scBf N)
      (hfast : scBf N/4 ≤ spd F L false Zh i j)
      (hrow : (∃ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) ∧ F.mult L.I.a (shift Zh η) i j ≠ 0) →
        (4320*max 0 (Bs 1)) *
          (∑ k ∈ (Finset.univ.erase i).erase j,
            (F.Bw L.I.a Zh (Icc L.I.b L.T') i k+F.Bw L.I.a Zh (Icc L.I.b L.T') j k)) ≤ 1/4)
      (hQ : (∃ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) ∧ F.mult L.I.a (shift Zh η) i j ≠ 0) →
        ∀ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) → ∀ t ∈ Icc L.I.b L.T',
          ‖Qhat F L χ Zh (shift Zh η) i j t‖ ≤ scRf N/2 ∧
          ‖deriv (Qhat F L χ Zh (shift Zh η) i j) t‖ ≤ spd F L false Zh i j)
      (g : Pos → ℝ≥0∞) (hg : Measurable g)
      (hp : IsProbabilityMeasure (volume.withDensity g))
      (ν : Measure Pos) [IsProbabilityMeasure ν]
      (B : ℝ) (hB : 0 ≤ B) (hgB : ∀ x, g x ≤ ENNReal.ofReal B)
      (hu : ∀ x, 1 < ‖x‖ → g x = 0),
      let M : Fin 1 → Fin N × Fin N := fun _ => (i,j)
      let Z := fun ω => shift Zh (glue M ξ ω)
      (Measure.pi fun _ : Fin 1 => (volume.withDensity g).prod ν)
        {ω | Fine F L false (Z ω) (fun i j t => ypos F L false (Z ω) i j t +
          if F.mult L.I.a (Z ω) i j = 0 then 0 else Qhat F L χ Zh (Z ω) i j t)
          1 r (Icc L.I.b L.T') i j} ≤
        ENNReal.ofReal ((1024*B*(volume (ball (0:Pos) 1)).toReal*1001) * (r/scRf N)^2) := by
  classical
  obtain ⟨K,hK,hfix⟩ := hat_tests_fixed_branch_hits Cf hCf
  refine ⟨K,hK,?_⟩
  intro F N L χ P Bs T pad cf h Λ hL hOut hτ hτs hR hRτ hsmall hexp hgeom
    Zh i j hij ξ r hr hrR hd hs hRbf hfast hrow hQ g hg hp ν _ B hB hgB hu M Z
  let p : Fin 1 → Prop := fun _ => True
  let e₀ : {e // p e} := ⟨0,trivial⟩
  have huniq (e : {e // p e}) : e = e₀ := Subtype.ext (Subsingleton.elim _ _)
  let A (b : Bool) := {ω : Fin 1 → Pos × Pos |
    scBf N/2 ≤ spd F L false (Z ω) i j ∧ ∃ t ∈ Icc L.I.b L.T',
      ‖ypos F L false (Z ω) i j t + (if b then Qhat F L χ Zh (Z ω) i j t else 0)‖ ≤ r}
  let Q := ∃ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) ∧ F.mult L.I.a (shift Zh η) i j ≠ 0
  let A' := if Q then A true else ∅
  let E := {ω | Fine F L false (Z ω) (fun i j t => ypos F L false (Z ω) i j t +
      if F.mult L.I.a (Z ω) i j = 0 then 0 else Qhat F L χ Zh (Z ω) i j t)
      1 r (Icc L.I.b L.T') i j}
  let μ := Measure.pi fun _ : Fin 1 => (volume.withDensity g).prod ν
  let C := ENNReal.ofReal ((512*B*(volume (ball (0:Pos) 1)).toReal*1001)*(r/scRf N)^2)
  have hM : IsMatching M := by
    intro x y hxy
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subsingleton.elim x y)
      | inr y => exact (hij hxy).elim
    | inr x =>
      cases y with
      | inl y => exact (hij hxy.symm).elim
      | inr y => exact congrArg Sum.inr (Subsingleton.elim x y)
  have hsub : E ⊆ A false ∪ A' := by
    intro ω hω
    obtain ⟨_,hf,t,ht,hy⟩ := hω
    by_cases hm : F.mult L.I.a (Z ω) i j = 0
    · left
      exact ⟨hf,t,ht,by simpa [hm] using hy⟩
    · right
      have hQ' : Q := ⟨glue M ξ ω,probe_glue_unit M ξ ω,hm⟩
      simp only [A',ite_eq_left hQ']
      exact ⟨hf,t,ht,by simpa [hm] using hy⟩
  have hA (b : Bool) (hb : b = true → Q) : μ (A b) ≤ C := by
    have H := hfix L χ P Bs T pad cf h hL hOut hτ hτs hR hRτ hsmall hexp hgeom
      Zh M hM ξ p (fun _ => r) (fun _ => hr) (fun _ => hrR) hd hs hRbf (fun _ => hfast)
      (fun _ => b) (fun _ he => hrow (hb he)) (fun _ he => hQ (hb he))
      (fun _ => g) (fun _ => hg) (fun _ => hp) (fun _ => ν) B hB (fun _ => hgB) (fun _ => hu)
    have hAll : {ω | ∀ _ : {e // p e}, ω ∈ A b} = A b := by
      ext ω
      exact ⟨fun h => h e₀, fun h _ => h⟩
    have huniv : (Finset.univ : Finset {e // p e}) = {e₀} := by
      ext e
      simp [huniq e]
    change μ {ω | ∀ _ : {e // p e}, ω ∈ A b} ≤ ∏ _ : {e // p e}, C at H
    simpa only [hAll,huniv,Finset.prod_singleton] using H
  have hA' : μ A' ≤ C := by
    by_cases hq : Q
    · simpa [A', hq] using hA true (fun _ => hq)
    · simp [A',hq]
  calc
    _ ≤ μ (A false ∪ A') := measure_mono hsub
    _ ≤ μ (A false) + μ A' := measure_union_le _ _
    _ ≤ C+C := add_le_add (hA false (by simp)) hA'
    _ = _ := by
      unfold C
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end ChaosF.Proofs
