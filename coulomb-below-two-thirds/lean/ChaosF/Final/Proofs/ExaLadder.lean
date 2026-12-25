module

public import ChaosF.Final.Proofs.ExaDatum
public import RepulsiveChaos.Final.Example.Ladder

/-! # The ladder `C^2 → C^3 → … → C^m` in `x` for every order (copy of Part D's `Ladder.lean`
with the restrictions `m ≤ 4`, `m ≤ 3` removed; `exa_derivs` replaces `exampleDensity_derivs`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

theorem exa_field_jet_top {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ)
    {m : ℕ} (hm2 : 2 ≤ m) (hM : MS f φ m) :
    JetH unitW (1 / 2 : ℝ) m Pos (fun t : TI => E f t) := by
  obtain ⟨C, c, hc, hf⟩ := exa_density_decay hS (by omega) hM
  obtain ⟨R₀, hR₀, hV⟩ := ex_velocity_integral m hc
  obtain ⟨C₀, hC₀, hK⟩ := kernelConv_holder_top m
  have hEk : ∀ t : ℝ, E f t = CoulombCutoff.kernelConv 1 (fun x : Pos => ∫ v : Pos, f t (x, v)) :=
    fun t => CoulombCutoff.selfField_eq_kernelConv 1 f t
  have hall : ∀ t ∈ Icc (-1 : ℝ) 2, ContDiff ℝ m (E f t) ∧
      (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j (E f t) x‖ ≤ C₀ * (|C| * R₀)) ∧
      ∀ x y : Pos, ‖x - y‖ ≤ 1 →
        ‖iteratedFDeriv ℝ m (E f t) x - iteratedFDeriv ℝ m (E f t) y‖ ≤
          C₀ * (|C| * R₀) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
    intro t ht
    obtain ⟨h1, h2, h3, h4⟩ := hV C (f t) (hf t ht).1 (hf t ht).2
    obtain ⟨k1, k2, k3⟩ := hK _ _ h1 h3 h2 h4
    rw [hEk t]
    exact ⟨k1, fun j hj x => k2 j hj x, k3⟩
  exact jet_of_holder_uniform (g := fun t : ℝ => E f t) (a := -1) (b := 2) (by norm_num)
    (by norm_num) (by omega) hS.sol.field_continuous (C₀ * (|C| * R₀))
    (fun t ht => (hall t ht).1)
    (fun t ht j hj1 hj2 x => (hall t ht).2.1 j hj2 x)
    (fun t ht x y hxy => (hall t ht).2.2 x y hxy)

theorem exa_density_jet {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) (hM : MS f φ 1)
    {m : ℕ} (hm1 : 1 ≤ m) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hφ : JetH unitW β m Phase (fun p : TI × TI => φ p.1 p.2)) :
    ∃ c : ℝ, 0 < c ∧ JetH (expW c) β m ℝ (fun t : TI => f t) ∧
      ∃ K : ℝ, ∀ (t : TI) (z : Phase), ‖f t z‖ ≤ K * expW c z := by
  obtain ⟨hsmooth, -⟩ := exampleDensity_derivs
  obtain ⟨C0, c0, hc0, hd0⟩ := exa_derivs (m + 1)
  have hdb : ∀ w : Phase, ‖exampleDensity w‖ ≤ C0 * expW c0 w := fun w => by
    have := hd0 0 (Nat.zero_le _) w
    rwa [norm_iteratedFDeriv_zero] at this
  obtain ⟨A, hA1, hAt⟩ := ex_tail hS hM
  obtain ⟨C, hC⟩ := hM
  have hApos : 0 < A := by linarith
  have hc' : 0 < c0 / A := div_pos hc0 hApos
  have htailw : ∀ (t : ℝ), t ∈ I2 → ∀ z : Phase,
      expW c0 (φ 0 t z) ≤ Real.exp c0 * expW (c0 / A) z := by
    intro t ht z
    have h := hAt t ht z
    have key : c0 / A * ‖z‖ ≤ c0 * (‖φ 0 t z‖ + 1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hApos]
      nlinarith [mul_le_mul_of_nonneg_left h hc0.le]
    unfold expW
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  refine ⟨c0 / A, hc', ?_, ?_⟩
  · have hφ' : JetH unitW β m Phase (fun (i : TI) (y : Phase) => φ 0 i.1 y) :=
      jet_reindex m hφ (h := fun t : TI => ((⟨0, by norm_num, by norm_num⟩ : TI), t)) (continuous_const.prodMk continuous_id)
    have hbase : JetH (expW c0) β m ℝ (fun _ : Unit => exampleDensity) := by
      rcases hβ0.eq_or_lt with h0 | hpos
      · subst h0
        exact jet_of_contDiff_zero (ex_expW_slow hc0.le) m (hsmooth.of_le (mod_cast le_top))
          ⟨C0, fun j hj y => hd0 j (by omega) y⟩
      · exact jet_of_contDiff_succ (ex_expW_slow hc0.le) hβ0 hβ1 m
          (hsmooth.of_le (mod_cast le_top)) ⟨C0, fun j hj y => hd0 j hj y⟩
    have hg0 : ∃ K : ℝ, ∀ y, ‖exampleDensity y‖ ≤ K * expW c0 y := ⟨C0, fun y => hdb y⟩
    have hφc : Continuous (fun p : TI × Phase => φ 0 p.1.1 p.2) :=
      (CoulombCutoff.IsVlasovCharacteristic.continuous_aux hS.sol hS.char).comp
        (continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    have hL : ∃ L : ℝ, ∀ (i : TI) (y y' : Phase),
        ‖φ 0 i.1 y - φ 0 i.1 y'‖ ≤ L * ‖y - y'‖ := by
      refine ⟨C, fun i y y' => ?_⟩
      have hi := (hC i.1 i.2).2 0 ⟨by norm_num, by norm_num⟩
      have hdiff : ∀ x : Phase, DifferentiableAt ℝ (φ 0 i.1) x := fun x =>
        (hi.1.differentiable one_ne_zero x)
      have hbd : ∀ x ∈ (Set.univ : Set Phase), ‖fderiv ℝ (φ 0 i.1) x‖ ≤ C := fun x _ => by
        have := hi.2 1 le_rfl le_rfl x
        rwa [norm_iteratedFDeriv_one] at this
      exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hdiff x) hbd convex_univ
        (Set.mem_univ y') (Set.mem_univ y)
    have htail : ∃ A' : ℝ, ∀ (i : TI) (y : Phase),
        expW c0 (φ 0 i.1 y) ≤ A' * expW (c0 / A) y :=
      ⟨Real.exp c0, fun i y => htailw i.1 i.2 y⟩
    have key := jet_comp (ex_expW_slow hc0.le) (ex_expW_slow hc'.le) hβ0 hβ1 m hbase hg0
      (φ := fun (i : TI) (y : Phase) => φ 0 i.1 y) (fun _ => hφ') hφc hL htail
    have hfun : (fun t : TI => f t) = (fun (i : TI) (y : Phase) => exampleDensity (φ 0 i.1 y)) := by
      funext t z; exact ex_f_eq hS t.1 z
    rw [hfun]
    exact key
  · refine ⟨|C0| * Real.exp c0, fun t z => ?_⟩
    rw [ex_f_eq hS t.1 z]
    have h2 : C0 * expW c0 (φ 0 t.1 z) ≤ |C0| * (Real.exp c0 * expW (c0 / A) z) :=
      mul_le_mul (le_abs_self C0) (htailw t.1 t.2 z) (by unfold expW; positivity) (abs_nonneg _)
    calc ‖exampleDensity (φ 0 t.1 z)‖ ≤ C0 * expW c0 (φ 0 t.1 z) := hdb _
      _ ≤ |C0| * (Real.exp c0 * expW (c0 / A) z) := h2
      _ = (|C0| * Real.exp c0) * expW (c0 / A) z := by ring

theorem exa_field_next {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ)
    {m : ℕ} (hm2 : 2 ≤ m) (hM : MS f φ m)
    (hφ : JetH unitW (1 / 2 : ℝ) m Phase (fun p : TI × TI => φ p.1 p.2)) :
    JetH unitW (1 / 2 : ℝ) (m + 1) Pos (fun t : TI => E f t) := by
  have hM1 : MS f φ 1 := ms_le (by omega) hM
  obtain ⟨c, hc, hfJ, Kd, hKd⟩ := exa_density_jet hS hM1 (m := m) (β := 1 / 2) (by omega)
    (by norm_num) (by norm_num) hφ
  obtain ⟨Hv, hHv⟩ := ex_velocity_integral_holder m hc (β := 1 / 2) (by norm_num) (fun t : TI => f t) hfJ
    ⟨Kd, hKd⟩
  obtain ⟨C1, c1, hc1, hf⟩ := exa_density_decay hS (by omega) hM
  obtain ⟨R₀, hR₀, hV⟩ := ex_velocity_integral m hc1
  obtain ⟨C₀, hC₀, hKN⟩ := kernelConv_next m
  have hfull : ∀ t : TI, ContDiff ℝ (m + 1) (E f t.1) ∧
      (∀ j ≤ m + 1, ∀ x, ‖iteratedFDeriv ℝ j (E f t.1) x‖ ≤
        C₀ * (|C1| * R₀ + (|Hv| + 2 * (|C1| * R₀)))) ∧
      ∀ x y : Pos, ‖x - y‖ ≤ 1 →
        ‖iteratedFDeriv ℝ (m + 1) (E f t.1) x - iteratedFDeriv ℝ (m + 1) (E f t.1) y‖ ≤
          C₀ * (|C1| * R₀ + (|Hv| + 2 * (|C1| * R₀))) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
    intro t
    obtain ⟨h1, h2, h3, h4⟩ := hV C1 (f t.1) (hf t.1 t.2).1 (hf t.1 t.2).2
    have hglob := kl_holder_global (A := iteratedFDeriv ℝ m (fun x : Pos => ∫ v : Pos, f t.1 (x, v)))
      (H := Hv) (R := |C1| * R₀) (fun x => h2 m le_rfl x) (fun x y hxy => hHv t x y hxy)
    obtain ⟨k1, k2, k3⟩ := hKN (fun x : Pos => ∫ v : Pos, f t.1 (x, v)) (|C1| * R₀)
      (|Hv| + 2 * (|C1| * R₀)) h1 h3 h2 h4 hglob
    have hEk : E f t.1 = CoulombCutoff.kernelConv 1 (fun x : Pos => ∫ v : Pos, f t.1 (x, v)) :=
      CoulombCutoff.selfField_eq_kernelConv 1 f t.1
    rw [hEk]
    exact ⟨k1, k2, k3⟩
  exact jet_of_holder_uniform (g := fun t : ℝ => E f t) (a := -1) (b := 2) (by norm_num)
    (by norm_num) (by omega) hS.sol.field_continuous _
    (fun t ht => (hfull ⟨t, ht⟩).1)
    (fun t ht j hj1 hj2 x => (hfull ⟨t, ht⟩).2.1 j hj2 x)
    (fun t ht x y hxy => (hfull ⟨t, ht⟩).2.2 x y hxy)

theorem exa_ladder_step {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) {m : ℕ}
    (hm2 : 2 ≤ m) (h : LS f φ m) : LS f φ (m + 1) := by
  obtain ⟨hM, hE⟩ := h
  have hφ1 : JetH unitW (1 / 2 : ℝ) m Phase (fun p : TI × TI => φ p.1 p.2) :=
    vlasov_flow_jet hS (by norm_num) (by norm_num) (by omega) hE
  have hE1 : JetH unitW (1 / 2 : ℝ) (m + 1) Pos (fun t : TI => E f t) :=
    exa_field_next hS hm2 hM hφ1
  have hφ2 : JetH unitW (1 / 2 : ℝ) (m + 1) Phase (fun p : TI × TI => φ p.1 p.2) :=
    vlasov_flow_jet hS (by norm_num) (by norm_num) (by omega) hE1
  obtain ⟨hcdE, ⟨KE, hKE⟩, -, -⟩ := jet_to_contDiff (m + 1) hE1
  obtain ⟨hcdφ, ⟨Kφ, hKφ⟩, -, -⟩ := jet_to_contDiff (m + 1) hφ2
  obtain ⟨C, hC⟩ := hM
  refine ⟨⟨max (max C KE) Kφ, fun t ht => ⟨⟨hcdE ⟨t, ht⟩, fun j hj x => ?_⟩,
    fun s hs => ⟨hcdφ (⟨s, hs⟩, ⟨t, ht⟩), fun j hj1 hj2 z => ?_⟩⟩⟩, hE1⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hpos
    · exact ((hC t ht).1.2 0 (Nat.zero_le _) x).trans ((le_max_left C KE).trans (le_max_left _ _))
    · have h := hKE ⟨t, ht⟩ x j hpos hj
      rw [show unitW x = 1 from rfl, mul_one] at h
      exact h.trans ((le_max_right C KE).trans (le_max_left _ _))
  · have h := hKφ (⟨s, hs⟩, ⟨t, ht⟩) z j hj1 hj2
    rw [show unitW z = 1 from rfl, mul_one] at h
    exact h.trans (le_max_right _ _)

/-- The ladder for every order `m ≥ 2`. -/
theorem exa_ladder {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) :
    ∀ m, 2 ≤ m → LS f φ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ex_ladder_base hS
  | succ k hk ih => exact exa_ladder_step hS hk ih

end ChaosF.Proofs
