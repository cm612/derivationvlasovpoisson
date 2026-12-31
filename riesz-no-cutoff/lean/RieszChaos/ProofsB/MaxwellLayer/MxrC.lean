module

public import RieszChaos.ProofsB.MaxwellLayer.MxrA
public import RieszChaos.ProofsB.MaxwellLayer.MxrB
public import RieszChaos.ProofsB.Zero.ZflFlow
public import RieszChaos.ProofsB.StrongProfile.Jet.Jet

/-! # The logarithm of a Maxwell profile (`mxr_log`)

The characteristic flow `φ` of the flat Vlasov field has jets in `(t,z)` on `[0,T+1]`
(`flow_jet`). Composing these jets with the jets of `log f_0` (`mxr_log0_all`) by `jet_comp`, with
the polynomial weights `⟨z⟩^k`, gives the jets of `log f_t = log f_0 ∘ φ_{0,t}`, from which the
fields of `MxrJet` follow. The same argument gives the density `f_t` (see `MxrC2`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal ContDiff
open RepulsiveChaos.ExampleSplit

namespace RieszChaos

namespace ProofsB.Mxw

/-- The weight `⟨z⟩^k` is slowly varying. -/
theorem mxr_slow_pow (k : ℕ) : SlowW (fun y : Phase => japaneseBracket y ^ k) :=
  ⟨fun y => pow_nonneg (japaneseBracket_pos y).le k, (5 : ℝ) ^ k,
    fun y y' hy => mxr_brk_pow_slow k y y' hy⟩

/-- Orders of all derivatives of a function with polynomial bounds, with common constants up to a
given order. -/
theorem mxr_all_orders {F : Phase → ℝ}
    (H : ∀ j : ℕ, ∃ (k : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ j F z‖ ≤ K * japaneseBracket z ^ k) (m : ℕ) :
    ∃ (k : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ j ≤ m, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j F z‖ ≤ K * japaneseBracket z ^ k := by
  choose kf Kf hKf hf using H
  refine ⟨∑ i ∈ Finset.range (m + 1), kf i, ∑ i ∈ Finset.range (m + 1), Kf i,
    Finset.sum_nonneg fun i _ => hKf i, fun j hj z => ?_⟩
  have hmem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have hk : kf j ≤ ∑ i ∈ Finset.range (m + 1), kf i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le _) hmem
  have hK : Kf j ≤ ∑ i ∈ Finset.range (m + 1), Kf i :=
    Finset.single_le_sum (fun i _ => hKf i) hmem
  have hb := one_le_japaneseBracket z
  calc _ ≤ Kf j * japaneseBracket z ^ kf j := hf j z
    _ ≤ (∑ i ∈ Finset.range (m + 1), Kf i) *
        japaneseBracket z ^ (∑ i ∈ Finset.range (m + 1), kf i) :=
      mul_le_mul hK (pow_le_pow_right₀ hb hk) (pow_nonneg (japaneseBracket_pos z).le _)
        (Finset.sum_nonneg fun i _ => hKf i)

/-- The jets of `log f_0` up to every order, with a common weight. -/
theorem mxr_log0_all {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) (m : ℕ) :
    ∃ (k : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ j ≤ m, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun w => Real.log (f 0 w)) z‖ ≤ K * japaneseBracket z ^ k :=
  mxr_all_orders (fun j => mxr_log0_jet h j) m

/-- The characteristic flow of a Maxwell profile has jets of every order on `[0,T+1]` in `(t,z)`. -/
theorem mxr_flow_jet {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) :
    ∃ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristicFamily 2 T f φ ∧
      CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (RieszChaos.FlatM4.pr_G 2 T f)) φ ∧
      ∀ m : ℕ, 1 ≤ m → JetH unitW 0 m Phase
        (fun (t : ↥(profileTimeInterval T)) (z : Phase) => φ 0 t.1 z) := by
  have hf := mxr_flat h
  obtain ⟨φ, hφchar, hφflow⟩ :=
    RieszChaos.FlatM4.pr_vlasov_characteristics mxt_isRieszExponent_two hf
  refine ⟨φ, hφchar, hφflow, fun m hm => ?_⟩
  have hFjet := zfl_jetH_vlasovField mxt_isRieszExponent_two hf hm
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [h.hT]⟩
  let S : Set (ℝ × ℝ) := profileTimeInterval T ×ˢ profileTimeInterval T
  have hS : Bornology.IsBounded S :=
    Bornology.IsBounded.prod (Metric.isBounded_Icc 0 (T + 1)) (Metric.isBounded_Icc 0 (T + 1))
  have hflowJ := flow_jet (β := 0) le_rfl zero_le_one hm hFjet hφflow S hS
  have hmap : Continuous (fun t : ↥(profileTimeInterval T) =>
      (⟨((0 : ℝ), t.1), ⟨h0, t.2⟩⟩ : S)) :=
    Continuous.subtype_mk (continuous_const.prodMk continuous_subtypeVal) _
  exact jet_reindex m hflowJ hmap

/-- Under the flow, the phase map is jointly continuous, Lipschitz, and bounded at the origin. -/
theorem mxr_flow_facts {T : ℝ} {Ψ : ↥(profileTimeInterval T) → Phase → Phase}
    (hJ : ∀ m : ℕ, 1 ≤ m → JetH unitW 0 m Phase Ψ) :
    Continuous (fun p : ↥(profileTimeInterval T) × Phase => Ψ p.1 p.2) ∧
    (∃ L : ℝ, 0 ≤ L ∧ ∀ (i : ↥(profileTimeInterval T)) (y y' : Phase),
      ‖Ψ i y - Ψ i y'‖ ≤ L * ‖y - y'‖) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ i : ↥(profileTimeInterval T), ‖Ψ i 0‖ ≤ M) := by
  have h1 := hJ 1 le_rfl
  have hcont : Continuous (fun p : ↥(profileTimeInterval T) × Phase => Ψ p.1 p.2) := by
    rw [JetH] at h1
    exact h1.1
  obtain ⟨hcd, ⟨K, hK⟩, -, -⟩ := jet_to_contDiff 1 h1
  refine ⟨hcont, ⟨max K 0, le_max_right _ _, fun i y y' => ?_⟩, ?_⟩
  · have hd : ∀ x ∈ (univ : Set Phase), DifferentiableAt ℝ (Ψ i) x :=
      fun x _ => (hcd i).differentiable (by simp) x
    have hb : ∀ x ∈ (univ : Set Phase), ‖fderiv ℝ (Ψ i) x‖ ≤ max K 0 := by
      intro x _
      have h2 := hK i x 1 le_rfl le_rfl
      rw [norm_iteratedFDeriv_one] at h2
      simp only [unitW, mul_one] at h2
      exact h2.trans (le_max_left _ _)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hd hb convex_univ
      (mem_univ y') (mem_univ y)
  · have : CompactSpace ↥(profileTimeInterval T) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hcont0 : ContinuousOn (fun i : ↥(profileTimeInterval T) => Ψ i 0) univ :=
      (hcont.comp (continuous_id.prodMk continuous_const)).continuousOn
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont0
    exact ⟨max M 0, le_max_right _ _, fun i => (hM i (mem_univ _)).trans (le_max_left _ _)⟩

/-- The flow is polynomially bounded: `⟨Ψ_t z⟩^k ≤ A ⟨z⟩^k` uniformly in `t`. -/
theorem mxr_flow_tail {T : ℝ} {Ψ : ↥(profileTimeInterval T) → Phase → Phase}
    (hJ : ∀ m : ℕ, 1 ≤ m → JetH unitW 0 m Phase Ψ) (k : ℕ) :
    ∃ A : ℝ, ∀ (i : ↥(profileTimeInterval T)) (y : Phase),
      japaneseBracket (Ψ i y) ^ k ≤ A * japaneseBracket y ^ k := by
  obtain ⟨-, ⟨L, hL0, hL⟩, ⟨M, hM0, hM⟩⟩ := mxr_flow_facts hJ
  refine ⟨(1 + 2 * M + 2 * L) ^ k, fun i y => ?_⟩
  have hb := one_le_japaneseBracket y
  have hn : ‖Ψ i y‖ ≤ M + L * japaneseBracket y := by
    have e := norm_add_le (Ψ i 0) (Ψ i y - Ψ i 0)
    have e2 := hL i y 0
    rw [sub_zero] at e2
    have e3 : Ψ i 0 + (Ψ i y - Ψ i 0) = Ψ i y := by abel
    rw [e3] at e
    have := mxr_brk_norm y
    have h4 : L * ‖y‖ ≤ L * japaneseBracket y := mul_le_mul_of_nonneg_left this hL0
    linarith [hM i]
  have hstep : japaneseBracket (Ψ i y) ≤ (1 + 2 * M + 2 * L) * japaneseBracket y := by
    have h1 := mxr_brk_le_sum (Ψ i y)
    have h2 := norm_fst_le (Ψ i y)
    have h3 := norm_snd_le (Ψ i y)
    have hM1 : 1 + 2 * M ≤ (1 + 2 * M) * japaneseBracket y := by
      nlinarith
    have e4 : (1 + 2 * M + 2 * L) * japaneseBracket y =
        (1 + 2 * M) * japaneseBracket y + 2 * (L * japaneseBracket y) := by ring
    rw [e4]
    linarith
  calc japaneseBracket (Ψ i y) ^ k ≤ ((1 + 2 * M + 2 * L) * japaneseBracket y) ^ k :=
        pow_le_pow_left₀ (japaneseBracket_pos _).le hstep k
    _ = (1 + 2 * M + 2 * L) ^ k * japaneseBracket y ^ k := mul_pow _ _ _

/-- Jets of the composition `g ∘ Ψ` of a smooth function with the flow, with weights `⟨z⟩^k`. -/
theorem mxr_flow_fields {T : ℝ} (hT : 0 < T) {Ψ : ↥(profileTimeInterval T) → Phase → Phase}
    (hJ : ∀ m : ℕ, 1 ≤ m → JetH unitW 0 m Phase Ψ) {g : Phase → ℝ}
    (hgs : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgk : ∀ m : ℕ, ∃ (k : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ j ≤ m, ∀ y : Phase,
      ‖iteratedFDeriv ℝ j g y‖ ≤ K * japaneseBracket y ^ k)
    {G : ℝ → Phase → ℝ}
    (hG : ∀ t : ↥(profileTimeInterval T), G t.1 = fun z => g (Ψ t z)) :
    (∀ s ∈ profileTimeInterval T, ContDiff ℝ (⊤ : ℕ∞) (G s)) ∧
    (∀ n : ℕ, ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ n (G p.1) p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase))) ∧
    (∀ n : ℕ, ∃ (k : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (G s) z‖ ≤ K * japaneseBracket z ^ k) := by
  choose kf Kf hKf hf using hgk
  have hcomp : ∀ m : ℕ, JetH (fun y => japaneseBracket y ^ kf m) 0 m ℝ
      (fun (t : ↥(profileTimeInterval T)) (y : Phase) => g (Ψ t y)) := by
    intro m
    have hg : JetH (fun y => japaneseBracket y ^ kf m) 0 m ℝ (fun (_ : Unit) => g) :=
      jet_of_contDiff_zero (mxr_slow_pow (kf m)) m
        (hgs.of_le (by simp)) ⟨Kf m, hf m⟩
    have hg0 : ∃ K : ℝ, ∀ y, ‖g y‖ ≤ K * japaneseBracket y ^ kf m :=
      ⟨Kf m, fun y => by simpa using hf m 0 (Nat.zero_le _) y⟩
    obtain ⟨hc, ⟨L, -, hL⟩, -⟩ := mxr_flow_facts hJ
    exact jet_comp (mxr_slow_pow (kf m)) (mxr_slow_pow (kf m)) le_rfl zero_le_one m hg hg0
      (fun h => hJ m h) hc ⟨L, hL⟩ (mxr_flow_tail hJ (kf m))
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rw [show G s = fun z => g (Ψ ⟨s, hs⟩ z) from hG ⟨s, hs⟩]
    refine contDiff_infty.mpr fun n => ?_
    exact (jet_to_contDiff n (hcomp n)).1 ⟨s, hs⟩
  · intro n
    have hc := (jet_to_contDiff n (hcomp n)).2.2.1 n le_rfl
    have hle : (0 : ℝ) ≤ T + 1 := by linarith
    have hpc : Continuous (projIcc (0 : ℝ) (T + 1) hle) := continuous_projIcc
    have hr : Continuous (fun p : ℝ × Phase =>
        ((projIcc (0 : ℝ) (T + 1) hle p.1 : ↥(profileTimeInterval T)), p.2)) :=
      (hpc.comp continuous_fst).prodMk continuous_snd
    have hcr := hc.comp hr
    refine hcr.continuousOn.congr ?_
    rintro ⟨s, z⟩ hp
    have hpI : s ∈ profileTimeInterval T := hp.1
    have hproj : (projIcc (0 : ℝ) (T + 1) hle s : ↥(profileTimeInterval T)) = ⟨s, hpI⟩ :=
      projIcc_of_mem hle hpI
    have hGs : G s = fun z => g (Ψ ⟨s, hpI⟩ z) := hG ⟨s, hpI⟩
    show iteratedFDeriv ℝ n (G s) z =
      iteratedFDeriv ℝ n (fun y => g (Ψ (projIcc (0 : ℝ) (T + 1) hle s : ↥(profileTimeInterval T)) y)) z
    rw [hproj, hGs]
    rfl
  · intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 := hcomp 0
      rw [JetH] at h0
      obtain ⟨-, ⟨K', hK'⟩, -⟩ := h0
      refine ⟨kf 0, max K' 0, le_max_right _ _, fun s hs z => ?_⟩
      have hGs : G s = fun z => g (Ψ ⟨s, hs⟩ z) := hG ⟨s, hs⟩
      rw [hGs, norm_iteratedFDeriv_zero]
      exact (hK' ⟨s, hs⟩ z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg (japaneseBracket_pos z).le _))
    · obtain ⟨K', hK'⟩ := (jet_to_contDiff n (hcomp n)).2.1
      refine ⟨kf n, max K' 0, le_max_right _ _, fun s hs z => ?_⟩
      have hGs : G s = fun z => g (Ψ ⟨s, hs⟩ z) := hG ⟨s, hs⟩
      rw [hGs]
      exact (hK' ⟨s, hs⟩ z n hn le_rfl).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg (japaneseBracket_pos z).le _))

/-- The logarithm of a Maxwell profile is an `MxrJet` of order zero (`mxr_log`). -/
theorem mxr_log : MxrLog := by
  intro β T ρ₀ f h
  obtain ⟨φ, hφchar, hφflow, hJ⟩ := mxr_flow_jet h
  have hf := mxr_flat h
  have hdens : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, f t z = f 0 (φ 0 t z) :=
    fun t ht z => zfl_density_flow mxt_isRieszExponent_two hf hφchar hφflow ht z
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [h.hT]⟩
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun w : Phase => Real.log (f 0 w)) :=
    ((h.schwartz.contDiff 0 h0).log (fun w => (mxt_positive h 0 h0 w).ne'))
  obtain ⟨h1, h2, h3⟩ := mxr_flow_fields h.hT
    (Ψ := fun (t : ↥(profileTimeInterval T)) (z : Phase) => φ 0 t.1 z) hJ hsm
    (mxr_log0_all h) (G := fun s z => Real.log (f s z))
    (fun t => by
      funext z
      show Real.log (f t.1 z) = Real.log (f 0 (φ 0 t.1 z))
      rw [hdens t.1 t.2 z])
  refine { smooth := h1, cont := h2, bound := fun n => ?_ }
  obtain ⟨k, K, hK0, hK⟩ := h3 n
  exact ⟨k, K, hK0, fun s hs z => by simpa using hK s hs z⟩

end ProofsB.Mxw

end RieszChaos
