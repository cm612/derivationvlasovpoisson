module

public import ChaosF.Section7.Proofs.ArrExtIndep
public import ChaosF.Section7.Proofs.ArrProbeSets
public import ChaosF.Section7.Proofs.ArrProbeLift
public import ChaosF.Section7.Proofs.ArrProbeDensity
public import ChaosF.Section7.Proofs.ArrProbeFineGrid
public import ChaosF.Section7.Proofs.ArrProbeCount
public import ChaosF.Section7.Proofs.ArrProbeIndependent
public import ChaosF.Section7.Proofs.ArrProbeScales
public import ChaosF.Section7.Proofs.ArrProbeWindow
public import ChaosF.Section7.RestartDefs

/-! # Fine tuples conditioned on the colour of the external sources -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6 S7
open scoped ENNReal

theorem arr_ext_probe (P : Prof) (_hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (hκ : 0 < κ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool), N₀ ≤ N → F.Setup (L.I.from' back) P Bs T pad Cf cf N → L.I.a ∈ Icc F.α F.θ → L.I.a ≤ L.I.b → L.I.b ≤ L.T' → L.T' ≤ F.θ →
      ∀ (J : Finset (Fin N)) (Q Q' : Config N → (Fin (n+2) → Phase) → Prop),
      MeasurableSet {p : Config N × (Fin (n+2) → Phase) | Q' p.1 p.2} →
      (∀ X Y : Config N, (∀ i∈J, X i = Y i) → Q' X = Q' Y) →
      (∀ X w (ξ : Pos), ‖ξ‖ ≤ 3 → Q X w →
        Q' X (Function.update w 1 ((w 1).1 + scRf N • ξ,(w 1).2))) →
      ∀ m : ℝ, 0 ≤ m → (∀ X, (N : ℝ≥0∞)^(n+2) * (Measure.pi fun _ : Fin (n+2) =>
        RepulsiveChaos.markLaw F.E.f (L.I.from' back))
          (arr_probe_coarse N F (L.I.from' back) L.I.b L.T' (Q' X)) ≤ ENNReal.ofReal m) →
      ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ k : ℕ,
        productLaw F.E.f (L.I.from' back) N {Z | ∃ M : Fin k → Fin (n + 2) → Fin N, Function.Injective (Function.uncurry M) ∧
          ∀ e, (∀ i, M e i ∉ J) ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (M e 0) (M e 1) ∧ Q Z fun r => Z (M e r)} ≤ ENNReal.ofReal ((C * (z / scRf N) ^ 2 * m) ^ k / k.factorial) := by
  obtain ⟨C,hC,hlift⟩ := arr_probe_lift
  obtain ⟨K,hK,hdens⟩ := arr_probe_density P Bs T pad Cf cf
  obtain ⟨N₁,h₁⟩ := arr_probe_scales Cf κ hκ Bs
  obtain ⟨N₂,h₂⟩ := arr_probe_window P Bs T pad Cf cf
  let D := 202 * (4 * (4 + κ)) ^ 3
  have hD : 0 < D := by unfold D; positivity
  refine ⟨K*C*D, by positivity, N₁ + N₂ + 2, ?_⟩
  intro F N L back hN h _ hab _ hT J Q Q' hQ hJ hQQ' m hm hmean z hz k
  let s := L.I.from' back
  let b := L.I.b
  have hb : s ≤ b := by
    cases back
    · exact hab
    · exact le_rfl
  obtain ⟨hexp,hsmall,hκρ,hd,hs,hr⟩ := h₁ N (by omega) (by omega)
  obtain ⟨hpad,hρ,hε⟩ := h₂ F N s (by omega) h
  obtain ⟨hg,hcomp,hμ,hprob⟩ := hdens F N s h
  let ν := RepulsiveChaos.markLaw F.E.f s
  let _ : IsProbabilityMeasure ν := hprob
  let μ := Measure.pi (fun _ : Fin N => ν)
  let E (X) := arr_probe_coarse N F s b L.T' (Q' X)
  have hE : MeasurableSet {p : Config N × (Fin (n+2) → Phase) | p.2 ∈ E p.1} := by
    have htr : MeasurableSet (arr_probe_coarse N F s b L.T' (n:=n) (fun _ => True)) :=
      arr_probe_coarse_meas s P Bs T pad Cf cf h hpad b L.T' _ (by simp)
    convert hQ.inter (htr.preimage measurable_snd) using 1
    ext p
    simp [E,arr_probe_coarse]
  let q := ⨆ X, (Measure.pi fun _ : Fin (n+2) => ν) (E X)
  have hq : (N:ℝ≥0∞)^(n+2)*q ≤ ENNReal.ofReal m := by
    unfold q
    rw [ENNReal.mul_iSup]
    exact iSup_le hmean
  let W := fun p : Fin (n + 2) → Fin N => {Y : Config N |
    (∀ i, p i ∉ J) ∧ Fine F L back Y (ypos F L back Y) κ z (Icc b L.T') (p 0) (p 1) ∧
      Q Y fun r => Y (p r)}
  refine arr_probe_count_of_mean (k:=k) μ W q (K*C*D*(z/scRf N)^2) m (by positivity) hm hq ?_
  intro M hM
  by_cases hdis : ∀ e i, M e i ∉ J
  swap
  · have he : (⋂ e, W (M e)) = ∅ := Set.eq_empty_of_forall_notMem fun _ hh =>
      hdis (fun e => (mem_iInter.mp hh e).1)
    rw [he,measure_empty]
    exact bot_le
  let j : Fin k ↪ Fin N := ⟨fun e => M e 1, by
    intro u v huv
    have huv' : (u,(1 : Fin (n + 2))) = (v,1) := hM huv
    exact congrArg Prod.fst huv'⟩
  let A := {Y : Config N | ∀ e, Y ∈ arr_probe_fine F s b L.T' κ z (M e 1) (M e 0)}
  let B := {Y : Config N | ∀ e, (fun r => Y (M e r)) ∈ E Y}
  have hA : MeasurableSet A := by
    unfold A
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun e =>
      arr_probe_fine_meas s P Bs T pad Cf cf h b L.T' (κ*z) hb hT (M e 1) (M e 0)
  have hB : MeasurableSet B := by
    unfold B
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun e =>
      hE.preimage (measurable_id.prodMk (measurable_pi_iff.mpr fun r => measurable_pi_apply (M e r)))
  have hWA : (⋂ e, W (M e)) ⊆ A := by
    intro Y hY e
    exact arr_probe_reverse F s b L.T' κ z (M e 0) (M e 1) (mem_iInter.mp hY e).2.1.2
  have hWB : ∀ Y ∈ ⋂ e, W (M e), ∀ ξ : Fin N → Pos, (∀ i ∈ Finset.univ.image j, ‖ξ i‖ ≤ 1) →
      Y + arrShift (Finset.univ.image j) (scRf N) ξ ∈ B := by
    intro Y hY ξ hξ e
    have he := mem_iInter.mp hY e
    have hj : ∀ i∈J, (Y + arrShift (Finset.univ.image j) (scRf N) ξ) i = Y i := by
      intro i hi
      have hout : i ∉ Finset.univ.image j := by
        intro hi'
        obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hi'
        exact hdis e 1 hi
      simp [arrShift,hout]
    unfold E
    rw [hJ _ _ hj]
    apply arr_probe_shift_fine s P Bs T pad Cf cf h hexp hs hr hb hT hz.2 hκ hκρ Y _ ξ hξ
      (M e) he.2.1.2 (Q' Y)
    rw [arr_probe_tuple M hM j (fun _ => rfl)]
    exact hQQ' Y _ _ ((hξ _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)).trans
      (by norm_num)) he.2.2
  have hν : μ B ≤ q^k := arr_ext_indep ν J E hE (fun X Y ht => by
    unfold E
    rw [hJ X Y ht]) M hM hdis
  rw [mul_pow, ← ENNReal.ofReal_pow (by positivity : 0 ≤ K*C*D*(z/scRf N)^2),
    mul_assoc (K*C) D]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hν bot_le)
  refine hlift j (scRf N) _ hg K hK hcomp μ hμ _ A B hA hB hWA hWB _ (by positivity) ?_
  intro Y hY
  apply arr_probe_fine_grid s Y _ (arr_probe_matching M hM) j (fun _ => rfl)
    P Bs T pad Cf cf h hexp hsmall hb hT (hε.trans_le hz.1) hz.2 (hz.2.trans hρ) hκ hκρ hd hs hr
  intro e
  change scBf N / 4 ≤ ‖(F.rel s Y (M e 1) (M e 0) F.α).2‖
  rw [Pred.rel, Prod.snd_sub, norm_sub_rev]
  exact (hY e).2.1

end ChaosF.Proofs
