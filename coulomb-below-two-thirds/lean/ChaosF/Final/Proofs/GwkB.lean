module

public import ChaosF.Gen.KernelTime
public import ChaosF.Final.Proofs.GclTested
public import ChaosF.Final.Proofs.ThcCont
public import ChaosF.Section2.Proofs.LikSpeedCap
public import ChaosF.Section2.Proofs.LikRateEqScoreSum
public import ChaosF.Section5.Proofs.MidTinyTail

/-! # Work bounds for a general velocity field, part B (prefix `gwk_`).

* `gwk_scoreSum_sub`: the score sum of a velocity field is linear in the kernel (general form of `frame_score_sub`).
* `gwk_near_path`: continuity and cap along the flow of the near and the full kernel (general form of
  `frame_stop_near_path`, `thc_cont`).
* `gwk_tested_prob`: the tested probability of `BaseData` environments (`gcl_tested_prob`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter Topology RepulsiveChaos

variable {T pad C c Cs : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ → Phase → Pos}

/-- The score sum of a velocity field is linear in the kernel (general form of `frame_score_sub`). -/
theorem gwk_scoreSum_sub (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {K L : Pos → Pos} (hKc : Continuous K) (hLc : Continuous L)
    (hKo : ∀ x, K (-x) = -K x) (hLo : ∀ x, L (-x) = -L x) {M M' : ℝ}
    (hK : ∀ x, ‖K x‖ ≤ M) (hL : ∀ x, ‖L x‖ ≤ M') {N : ℕ} (Z : Config N) :
    scoreSumS s f (fun x => K x - L x) t Z = scoreSumS s f K t Z - scoreSumS s f L t Z := by
  unfold scoreSumS pairSum
  simp_rw [gen_centredS_sub hf hs ht hKc.measurable hLc.measurable hKo hLo hK hL]
  simp only [Finset.sum_sub_distrib, mul_sub]

/-- Continuity of the general score sum along the flow of a good datum (general form of `thc_cont`). -/
theorem gwk_flow_cont (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {ζ : ℝ → ℝ} {β : ℝ} {N : ℕ}
    (Z₀ : Config N) (hZ : Z₀ ∈ goodInitial ζ β) {K : Pos → Pos} (hKc : Continuous K)
    (hKodd : ∀ x, K (-x) = -K x) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) :
    ContinuousOn (fun u => scoreSumS s f K u (particleFlow ζ β u Z₀)) (Icc 0 T) := by
  have hc := gen_centred_jointCont hf hs hKc hKodd hKb
  have hterm : ∀ i j : Fin N, ContinuousOn (fun u => centredS s f K u
      (particleFlow ζ β u Z₀ i) (particleFlow ζ β u Z₀ j)) (Icc 0 T) := by
    intro i j
    have hmap : Continuous (fun u : ℝ => (u, particleFlow ζ β u Z₀ i, particleFlow ζ β u Z₀ j)) :=
      continuous_id.prodMk ((thc_flow_cont ζ β Z₀ hZ i).prodMk (thc_flow_cont ζ β Z₀ hZ j))
    refine ContinuousOn.comp (g := fun q : ℝ × Phase × Phase => centredS s f K q.1 q.2.1 q.2.2)
      (f := fun u : ℝ => (u, particleFlow ζ β u Z₀ i, particleFlow ζ β u Z₀ j)) hc hmap.continuousOn ?_
    intro u hu
    exact ⟨⟨by linarith [hu.1, hf.pad_pos], by linarith [hu.2, hf.pad_pos]⟩, mem_univ _, mem_univ _⟩
  unfold scoreSumS pairSum
  refine ContinuousOn.mul continuousOn_const ?_
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => hterm i j

/-- Continuity and the cap along the flow, for the full core kernel and for the near kernel
`chi(|x|/tau) K_eps` (general form of `frame_stop_near_path`). -/
theorem gwk_near_path (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {ζ : ℝ → ℝ} (hζ : Cutoff ζ)
    {χ : ℝ → ℝ} (hχ : RadialCutoff χ) {β : ℝ} (hβ : BetaRange β) {N : ℕ} (hN : 2 ≤ N) (Z₀ : Config N)
    (hZ : Z₀ ∈ goodInitial ζ β) :
    ContinuousOn (fun u => scoreSumS s f (radialForce χ (coreForce ζ (coreRadius β N)) (scTau N)) u
      (particleFlow ζ β u Z₀)) (Icc 0 T) ∧
    ContinuousOn (fun u => scoreSumS s f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)) (Icc 0 T) ∧
    (∀ u ∈ Icc 0 T, |scoreSumS s f (radialForce χ (coreForce ζ (coreRadius β N)) (scTau N)) u
      (particleFlow ζ β u Z₀)| ≤ 64 * Cs * (N : ℝ) ^ 4) ∧
    (∀ u ∈ Icc 0 T, |scoreSumS s f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)| ≤
      64 * Cs * (N : ℝ) ^ 4) := by
  have hn : 1 ≤ N := by omega
  have hε : 0 < coreRadius β N := ChaosF.Proofs.lk_sc_pos β hn
  have hβ1 : β ≤ 1 := by linarith [hβ.2]
  have hKc : Continuous (coreForce ζ (coreRadius β N)) := thc_coreForce_cont hζ hε
  have hKodd : ∀ x, coreForce ζ (coreRadius β N) (-x) = -coreForce ζ (coreRadius β N) x :=
    fun x => coreForce_neg ζ _ x
  have hKb : ∀ x, ‖coreForce ζ (coreRadius β N) x‖ ≤ 8 * (N : ℝ) ^ 2 := ChaosF.Proofs.sc_core_bound ζ hζ hβ1 hn
  have hRc : Continuous (radialForce χ (coreForce ζ (coreRadius β N)) (scTau N)) :=
    ChaosF.Proofs.mid_radialForce_cont χ hχ _ hKc _
  have hRodd : ∀ x, radialForce χ (coreForce ζ (coreRadius β N)) (scTau N) (-x) =
      -radialForce χ (coreForce ζ (coreRadius β N)) (scTau N) x :=
    fun x => ChaosF.Proofs.mid_radialForce_odd χ _ hKodd _ x
  have hRb : ∀ x, ‖radialForce χ (coreForce ζ (coreRadius β N)) (scTau N) x‖ ≤ 8 * (N : ℝ) ^ 2 := by
    intro x
    unfold radialForce
    rw [norm_smul, Real.norm_of_nonneg (hχ.range _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ.range _).2).trans (hKb x)
  have hcap : ∀ (K : Pos → Pos), Continuous K → (∀ x, K (-x) = -K x) → (∀ x, ‖K x‖ ≤ 8 * (N : ℝ) ^ 2) →
      ∀ u ∈ Icc 0 T, |scoreSumS s f K u (particleFlow ζ β u Z₀)| ≤ 64 * Cs * (N : ℝ) ^ 4 := by
    intro K hK ho hb u hu
    have h := gen_scoreSum_cap hf hs hK ho (by positivity : (0 : ℝ) ≤ 8 * (N : ℝ) ^ 2) hb
      (gen_stop_padded hf hu) hn (particleFlow ζ β u Z₀)
    have he : (N : ℝ) ^ 2 * (8 * Cs * (8 * (N : ℝ) ^ 2)) = 64 * Cs * (N : ℝ) ^ 4 := by ring
    linarith [he]
  exact ⟨gwk_flow_cont hf hs Z₀ hZ hRc hRodd hRb, gwk_flow_cont hf hs Z₀ hZ hKc hKodd hKb,
    hcap _ hRc hRodd hRb, hcap _ hKc hKodd hKb⟩

/-- The tested probability for `BaseData` environments (`gcl_tested_prob`, with the reference flow as an extra
hypothesis which the proof does not use). -/
theorem gwk_tested_prob (pad Cf cf B a : ℝ) (hB : 0 < B) (ha : B + 1 ≤ a) (mt : ℕ) :
    ∃ N₀ : ℕ, ∀ E : Env, BaseData E.T pad Cf cf E.f → Cutoff E.ζ → BetaRange E.β → ReferenceFlow E.T pad E.f E.φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : (ℝ → Config N) → ℝ → Prop, Tested E a mt Q →
      productLaw E.f 0 N {Z₀ | ∃ te ∈ obsMesh E.T N, te ≤ General.stopTime (E.K N) E.f E.T (B * likelihoodScale N) Z₀ ∧
          ¬ Q (fun t => particleFlow E.ζ E.β t Z₀) te} ≤
        ENNReal.ofReal (Real.exp (-(a - B - 1 / 2) * likelihoodScale N)) := by
  obtain ⟨N₀, h⟩ := ChaosF.Proofs.gcl_tested_prob pad Cf cf B a hB ha mt
  exact ⟨N₀, fun E hD hcut hβ _ => h E hD hcut hβ⟩

end ChaosF
