module

public import RieszChaos.ProofsB.DenseData.DexLadder

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Port of `AlphaTwo.TwoLadder` (second half): field jets, Vlasov flow and the ladder

The all-order ladder `dexLS T f φ m` for every `m ≥ 2`, for a general datum `F` and
horizon `T`; the datum enters only through `DexSetup` (see `DexLadder`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff
open RepulsiveChaos.ExampleSplit

namespace RieszChaos.ProofsB

open RieszChaos

/-- Top field regularity at level `m ≥ 2`. -/
theorem field_jet_top {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hS : DexSetup T F f φ) {m : ℕ} (hm2 : 2 ≤ m) (hM : dexMS T f φ m) :
    JetH unitW (1 / 2 : ℝ) m Pos (fun t : DexTI T => dexSelfE f t) := by
  obtain ⟨C, c, hc, hf⟩ := density_decay hS (by omega) hM
  obtain ⟨R₀, hR₀, hV⟩ := ex_velocity_integral m hc
  obtain ⟨C₀, hC₀, hK⟩ := kernelConv_holder_top m
  have hEk : ∀ t : ℝ, dexSelfE f t =
      CoulombCutoff.kernelConv 1 (fun x : Pos => ∫ v : Pos, f t (x, v)) :=
    fun t => CoulombCutoff.selfField_eq_kernelConv 1 f t
  have hall : ∀ t ∈ dexI T, ContDiff ℝ m (dexSelfE f t) ∧
      (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j (dexSelfE f t) x‖ ≤ C₀ * (|C| * R₀)) ∧
      ∀ x y : Pos, ‖x - y‖ ≤ 1 →
        ‖iteratedFDeriv ℝ m (dexSelfE f t) x - iteratedFDeriv ℝ m (dexSelfE f t) y‖ ≤
          C₀ * (|C| * R₀) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
    intro t ht
    obtain ⟨h1, h2, h3, h4⟩ := hV C (f t) (hf t ht).1 (hf t ht).2
    obtain ⟨k1, k2, k3⟩ := hK _ _ h1 h3 h2 h4
    rw [hEk t]
    exact ⟨k1, fun j hj x => k2 j hj x, k3⟩
  exact jet_of_holder_uniform (g := fun t : ℝ => dexSelfE f t) (a := -1) (b := T + 1)
    (by linarith [hS.hT]) (by norm_num) (by omega) hS.sol.field_continuous (C₀ * (|C| * R₀))
    (fun t ht => (hall t ht).1)
    (fun t ht j hj1 hj2 x => (hall t ht).2.1 j hj2 x)
    (fun t ht x y hxy => (hall t ht).2.2 x y hxy)

/-- One more derivative of the field. -/
theorem field_next {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hS : DexSetup T F f φ) {m : ℕ} (hm2 : 2 ≤ m) (hM : dexMS T f φ m)
    (hφ : JetH unitW (1 / 2 : ℝ) m Phase (fun p : DexTI T × DexTI T => φ p.1 p.2)) :
    JetH unitW (1 / 2 : ℝ) (m + 1) Pos (fun t : DexTI T => dexSelfE f t) := by
  have hM1 : dexMS T f φ 1 := dexMS_le (by omega) hM
  obtain ⟨c, hc, hfJ, Kd, hKd⟩ := density_jet hS hM1 (m := m) (by omega) (β := 1 / 2)
    (by norm_num) (by norm_num) hφ
  obtain ⟨Hv, hHv⟩ := dex_velocity_integral_holder m hc (β := 1 / 2) (by norm_num)
    (fun t : DexTI T => f t) hfJ ⟨Kd, hKd⟩
  obtain ⟨C1, c1, hc1, hf⟩ := density_decay hS (by omega) hM
  obtain ⟨R₀, hR₀, hV⟩ := ex_velocity_integral m hc1
  obtain ⟨C₀, hC₀, hKN⟩ := kernelConv_next m
  have hfull : ∀ t : DexTI T, ContDiff ℝ (m + 1) (dexSelfE f t.1) ∧
      (∀ j ≤ m + 1, ∀ x, ‖iteratedFDeriv ℝ j (dexSelfE f t.1) x‖ ≤
        C₀ * (|C1| * R₀ + (|Hv| + 2 * (|C1| * R₀)))) ∧
      ∀ x y : Pos, ‖x - y‖ ≤ 1 →
        ‖iteratedFDeriv ℝ (m + 1) (dexSelfE f t.1) x -
            iteratedFDeriv ℝ (m + 1) (dexSelfE f t.1) y‖ ≤
          C₀ * (|C1| * R₀ + (|Hv| + 2 * (|C1| * R₀))) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
    intro t
    obtain ⟨h1, h2, h3, h4⟩ := hV C1 (f t.1) (hf t.1 t.2).1 (hf t.1 t.2).2
    have hglob := kl_holder_global (A := iteratedFDeriv ℝ m (fun x : Pos => ∫ v : Pos, f t.1 (x, v)))
      (H := Hv) (R := |C1| * R₀) (fun x => h2 m le_rfl x) (fun x y hxy => hHv t x y hxy)
    obtain ⟨k1, k2, k3⟩ := hKN (fun x : Pos => ∫ v : Pos, f t.1 (x, v)) (|C1| * R₀)
      (|Hv| + 2 * (|C1| * R₀)) h1 h3 h2 h4 hglob
    have hEk : dexSelfE f t.1 = CoulombCutoff.kernelConv 1 (fun x : Pos => ∫ v : Pos, f t.1 (x, v)) :=
      CoulombCutoff.selfField_eq_kernelConv 1 f t.1
    rw [hEk]
    exact ⟨k1, k2, k3⟩
  exact jet_of_holder_uniform (g := fun t : ℝ => dexSelfE f t) (a := -1) (b := T + 1)
    (by linarith [hS.hT]) (by norm_num) (by omega) hS.sol.field_continuous _
    (fun t ht => (hfull ⟨t, ht⟩).1)
    (fun t ht j hj1 hj2 x => (hfull ⟨t, ht⟩).2.1 j hj2 x)
    (fun t ht x y hxy => (hfull ⟨t, ht⟩).2.2 x y hxy)

/-- (F6) The Vlasov flow of the clamped field, reindexed on `[-1,T+1]²`. -/
theorem vlasov_flow_jet {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hS : DexSetup T F f φ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    (hE : JetH unitW β m Pos (fun t : DexTI T => dexSelfE f t)) :
    JetH unitW β m Phase (fun p : DexTI T × DexTI T => φ p.1 p.2) := by
  let c : ℝ → DexTI T := fun t =>
    ⟨max (-1) (min (T + 1) t), CoulombCutoff.clamp_mem_Icc (by linarith [hS.hT]) t⟩
  have hc : Continuous c := Continuous.subtype_mk (by fun_prop) _
  have hG := flow_jet_ops.reindex m hE hc
  have hG' : JetH unitW β m Pos (CoulombCutoff.clampedSelfField 1 f (-1) (T + 1)) := by
    have he : (fun t x => dexSelfE f (c t) x) = CoulombCutoff.clampedSelfField 1 f (-1) (T + 1) := by
      funext t x
      simp only [c, dexSelfE, CoulombCutoff.clampedSelfField]
    rw [he] at hG
    exact hG
  let Fv := CoulombCutoff.vlasovField (CoulombCutoff.clampedSelfField 1 f (-1) (T + 1))
  let L := (ContinuousLinearMap.inl ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ Pos Pos)
  have hvel : JetH unitW β m Phase (fun (_ : ℝ) y => L y) := flow_jet_ops.linear hβ0 hm L
  have hpos : JetH unitW β m Pos (fun t (y : Phase) =>
      CoulombCutoff.clampedSelfField 1 f (-1) (T + 1) t y.1) := by
    simpa using flow_jet_ops.affine hβ0 m (ContinuousLinearMap.fst ℝ Pos Pos) 0 hG'
  have hForce := flow_jet_ops.postcomp m (ContinuousLinearMap.inr ℝ Pos Pos) hpos
  have hFv : JetH unitW β m Phase Fv := by
    have h := flow_jet_ops.add m hvel hForce
    have he : (fun t (z : Phase) => L z + ContinuousLinearMap.inr ℝ Pos Pos
        (CoulombCutoff.clampedSelfField 1 f (-1) (T + 1) t z.1)) = Fv := by
      funext t z
      simp [L, Fv, CoulombCutoff.vlasovField]
    rw [he] at h
    exact h
  obtain ⟨ψ, hψ, _⟩ := hS.sol.exists_clampedFlow (a := (-1)) (b := T + 1)
    (by linarith [hS.hT])
  let S : Set (ℝ × ℝ) := Icc (-1) (T + 1) ×ˢ Icc (-1) (T + 1)
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hJ := flow_jet_of flow_jet_ops hβ0 hβ1 m hm hFv hψ S hSc.isBounded
  let q : DexTI T × DexTI T → S := fun p => ⟨(p.1, p.2), p.1.2, p.2.2⟩
  have hq : Continuous q :=
    Continuous.subtype_mk ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd)) _
  have hh := flow_jet_ops.reindex m hJ hq
  have he : (fun (p : DexTI T × DexTI T) y => ψ (q p).1.1 (q p).1.2 y) =
      (fun p y => φ p.1 p.2 y) := by
    funext p y
    exact congrFun (hS.char.eq_of_clampedFlow hS.sol hψ p.1.2 p.2.2).symm y
  rw [he] at hh
  exact hh

/-- Base level `2` of the ladder. -/
theorem ladder_base {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hS : DexSetup T F f φ) : dexLS T f φ 2 :=
  ⟨hS.base, field_jet_top hS (le_refl 2) hS.base⟩

/-- One step of the ladder. -/
theorem ladder_step {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hS : DexSetup T F f φ) {m : ℕ} (hm2 : 2 ≤ m) (h : dexLS T f φ m) : dexLS T f φ (m + 1) := by
  obtain ⟨hM, hE⟩ := h
  have hφ1 : JetH unitW (1 / 2 : ℝ) m Phase (fun p : DexTI T × DexTI T => φ p.1 p.2) :=
    vlasov_flow_jet hS (by norm_num) (by norm_num) (by omega) hE
  have hE1 : JetH unitW (1 / 2 : ℝ) (m + 1) Pos (fun t : DexTI T => dexSelfE f t) :=
    field_next hS hm2 hM hφ1
  have hφ2 : JetH unitW (1 / 2 : ℝ) (m + 1) Phase (fun p : DexTI T × DexTI T => φ p.1 p.2) :=
    vlasov_flow_jet hS (by norm_num) (by norm_num) (by omega) hE1
  obtain ⟨hcdE, ⟨KE, hKE⟩, -, -⟩ := jet_to_contDiff (m + 1) hE1
  obtain ⟨hcdφ, ⟨Kφ, hKφ⟩, -, -⟩ := jet_to_contDiff (m + 1) hφ2
  obtain ⟨C, hC⟩ := hM
  refine ⟨⟨max (max C KE) Kφ, fun t ht => ⟨⟨hcdE ⟨t, ht⟩, fun j hj x => ?_⟩,
    fun s hs => ⟨hcdφ (⟨s, hs⟩, ⟨t, ht⟩), fun j hj1 hj2 z => ?_⟩⟩⟩, hE1⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hpos
    · exact ((hC t ht).1.2 0 (Nat.zero_le _) x).trans
        ((le_max_left C KE).trans (le_max_left _ _))
    · have h := hKE ⟨t, ht⟩ x j hpos hj
      rw [show unitW x = 1 from rfl, mul_one] at h
      exact h.trans ((le_max_right C KE).trans (le_max_left _ _))
  · have h := hKφ (⟨s, hs⟩, ⟨t, ht⟩) z j hj1 hj2
    rw [show unitW z = 1 from rfl, mul_one] at h
    exact h.trans (le_max_right _ _)

/-- The ladder for every order `m ≥ 2`. -/
theorem ladder {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hS : DexSetup T F f φ) : ∀ m, 2 ≤ m → dexLS T f φ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ladder_base hS
  | succ k hk ih => exact ladder_step hS hk ih

lemma dex_positive {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hS : DexSetup T F f φ) (t : ℝ) (z : Phase) : 0 < f t z := by
  rw [f_eq_comp hS t z]
  exact hS.dat.pos _

lemma density_decay_nonneg {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hS : DexSetup T F f φ)
    {m : ℕ} (hm1 : 1 ≤ m) (hM : dexMS T f φ m) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ t ∈ dexI T, ContDiff ℝ m (f t) ∧
      ∀ j ≤ m, ∀ z : Phase, ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * expW c z := by
  obtain ⟨C, c, hc, hdec⟩ := density_decay hS hm1 hM
  have hC0 : 0 ≤ C := by
    have hpt := (hdec 0 (mem_dexI_zero hS.hT)).2 0 (Nat.zero_le _) 0
    rw [norm_iteratedFDeriv_zero] at hpt
    have hpos := dex_positive hS 0 0
    have he := (Real.exp_pos (c * ‖(0 : Phase)‖)).le
    have hnn : 0 ≤ ‖f 0 0‖ := norm_nonneg _
    by_contra hneg
    push Not at hneg
    have : C * expW c (0 : Phase) < 0 := mul_neg_of_neg_of_pos hneg (Real.exp_pos _)
    linarith
  exact ⟨C, c, hC0, hc, hdec⟩

end RieszChaos.ProofsB
