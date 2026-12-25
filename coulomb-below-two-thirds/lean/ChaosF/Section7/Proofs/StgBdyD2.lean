module

public import ChaosF.Section7.Proofs.StgBdyD
public import ChaosF.Section7.Proofs.StgBdyZ

/-! # Point B4 (K1), the main statement: the case `z ≤ y` of `stg_boundary` (Job STG, bdybrief B4)

`stg_bdy_K1`: the dyadic classes `(y₀, u₀, z₀)` (indices from `stg_dy_index_y`, `stg_dy_index_u` and the shells) are
the classes of `stg_class_z`; each class has the probability bound of `stg_k1_prob`; a boundary pair with `z ≤ y`
has its fine visit in `[b, b + σ]` (from `stg_bdy_time2`), so it belongs to the class of `(y, u, z)`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Classical MeasureTheory

/-- Number of `y`-classes. -/
noncomputable def k1Ky (N : ℕ) : ℕ := ⌈2 * (78393 * eta) * Real.log N⌉₊ + 1
/-- Number of `u`-classes. -/
noncomputable def k1Ku (N : ℕ) : ℕ := ⌈2 * (3 + 90000 * eta) * Real.log N⌉₊ + 1
/-- The dyadic radius `y₀ = R_∂ 2^{i+1}`. -/
noncomputable def k1Y (N : ℕ) (i : ℕ) : ℝ := scRdir N * 2 ^ (i + 1)
/-- The dyadic speed `u₀ = (b_f/4) 2^{j+1}`. -/
noncomputable def k1U (N : ℕ) (j : ℕ) : ℝ := scBf N / 4 * 2 ^ (j + 1)

/-- The index of a K1 class: a `y`-class, a `u`-class and a shell. -/
abbrev K1Idx (F : Pred) (N : ℕ) := Fin (k1Ky N) × Fin (k1Ku N) × ↥(shells F.E N)

/-- The admissible classes: `y₀ ≤ 2R`, `z₀ ≤ ρ`, `z₀ ≤ 2 y₀`. -/
def K1Valid (F : Pred) (N : ℕ) (e : K1Idx F N) : Prop :=
  k1Y N e.1.val ≤ 2 * scRf N ∧ (e.2.2 : ℝ) ≤ scRho N ∧ (e.2.2 : ℝ) ≤ 2 * k1Y N e.1.val

theorem stg_eps_pos (F : Pred) (N : ℕ) (hN : 1 ≤ N) : 0 < F.E.ε N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change 0 < coreRadius F.E.β N
  unfold coreRadius
  exact Real.rpow_pos_of_pos hN0 _

theorem stg_rdir_pos (N : ℕ) (hN : 1 ≤ N) : 0 < scRdir N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold scRdir scRf powScale
  exact mul_pos (Real.rpow_pos_of_pos hN0 _) (Real.rpow_pos_of_pos hN0 _)

theorem stg_bf_pos (N : ℕ) (hN : 1 ≤ N) : 0 < scBf N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold scBf powScale
  exact Real.rpow_pos_of_pos hN0 _

theorem stg_from_mem {N : ℕ} (L : Restart N) (back : Bool) (hab : L.I.a ≤ L.I.b) :
    L.I.a ≤ L.I.from' back ∧ L.I.from' back ≤ L.I.b := by
  cases back <;> simp [Step.from', hab]

/-- Arithmetic of the window of a K1 pair: the fine time `t₂` lies in `[b, b + min (C₀ yy/uu) (T'-b)]`. -/
theorem stg_k1_window (κ y z u yy uu C0 b T' t₁ t₂ : ℝ) (hκ : 0 < κ) (hC0 : C0 = 2 * (11 + 6 * κ))
    (hz : 0 < z) (hzy : z ≤ y) (hyy : y ≤ yy) (hyy2 : yy ≤ 2 * y) (huu1 : u ≤ uu) (huu2 : uu ≤ 2 * u)
    (hu0 : 0 < u) (ht₁ : t₁ ≤ b) (hb : b ≤ t₂) (ht2 : t₂ ≤ T') (ht12 : t₂ - t₁ ≤ (11 * y + 3 * κ * z) / u) :
    t₂ ≤ b + min (C0 * yy / uu) (T' - b) := by
  have huupos : 0 < uu := lt_of_lt_of_le hu0 huu1
  have hyypos : 0 ≤ yy := by linarith
  have hA0 : 0 ≤ 11 * y + 3 * κ * z := by nlinarith [mul_nonneg hκ.le hz.le]
  have hAle : 11 * y + 3 * κ * z ≤ (11 + 6 * κ) * yy := by
    nlinarith [mul_le_mul_of_nonneg_left (hzy.trans hyy) hκ.le, mul_nonneg hκ.le hyypos]
  have hkey : (11 * y + 3 * κ * z) / u ≤ C0 * yy / uu := by
    rw [div_le_div_iff₀ hu0 huupos]
    have s1 := mul_le_mul_of_nonneg_left huu2 hA0
    have s2 := mul_le_mul_of_nonneg_right hAle (by linarith : (0:ℝ) ≤ 2 * u)
    have s3 : C0 * yy * u = (11 + 6 * κ) * yy * (2 * u) := by rw [hC0]; ring
    nlinarith
  have hA : t₂ - b ≤ C0 * yy / uu := by linarith
  have hB : t₂ - b ≤ T' - b := by linarith
  have := le_min hA hB
  linarith

set_option maxHeartbeats 800000 in
/-- The main K1 statement. -/
theorem stg_bdy_K1 (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool), N₀ ≤ N →
      F.Setup (L.I.from' back) P Bs T pad Cf cf N → (∃ Λl : ℝ, L.Ok F Λl) → L.I.a ∈ Icc F.α F.θ →
      L.I.a ≤ L.I.b → L.I.b ≤ L.T' → L.T' ≤ F.θ →
      ∃ G : Set (Config N), SampleGood (a + 1) 1 (productLaw F.E.f (L.I.from' back) N) G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * (Real.log N) ^ m * likelihoodScale N ∧
          ∀ y ∈ Icc (scRdir N) (scRf N), ∀ u ∈ Icc (scBf N / 4) (4 * Real.log N ^ 2),
          ∀ z ∈ Icc (F.E.ε N) (scRho N), z ≤ y → ∀ 𝒮 : Finset (Fin 2 → Fin N),
            (∀ τ ∈ 𝒮, Function.Injective τ ∧ (∀ i, τ i ∉ O) ∧ u ≤ spd F L back Z (τ 0) (τ 1) ∧
              spd F L back Z (τ 0) (τ 1) ≤ 2 * u ∧ L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ≤ y ∧
              Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1)) →
            ∀ D : ℕ, (∀ v : Fin N, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ D) →
              (𝒮.card : ℝ) ≤ C * (N : ℝ) ^ 2 * y * z * z * u ^ 3 * D := by
  obtain ⟨C0, hC0def⟩ : ∃ c : ℝ, c = 2 * (11 + 6 * κ) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C0 := by rw [hC0def]; linarith
  obtain ⟨Mc, hMc, Np, hprob⟩ := stg_k1_prob P hP Bs T pad Cf cf κ C0 hκ hC0
  obtain ⟨Cι, hCιdef⟩ : ∃ c : ℝ, c = 16 * ((2 * (78393 * eta) + 2) * (2 * (3 + 90000 * eta) + 2)) := ⟨_, rfl⟩
  have hCι0 : 0 < Cι := by rw [hCιdef]; unfold eta; norm_num
  obtain ⟨Cc, hCc, mc, Nc, hcls⟩ := stg_class_z (n := 0) (a + 1) (by linarith) 4 Cι 3
  obtain ⟨Ns, hs⟩ := stg_scale_facts Cf
  refine ⟨Cc * (Mc * 64 + 1), mul_pos hCc (by linarith), mc,
    max (max (max Np Nc) (max Ns 16)) (⌈Cι⌉₊ + 3), ?_⟩
  intro F N L back hN hS hLex ha1 hab hbT hTθ
  obtain ⟨Λl, hL⟩ := hLex
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNp, hNc⟩, hNs, h16⟩, hNι⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNR : (16 : ℝ) ≤ N := by exact_mod_cast h16
  have hCιN : Cι ≤ (N : ℝ) := (Nat.le_ceil Cι).trans (by exact_mod_cast (show ⌈Cι⌉₊ ≤ N by omega))
  have hLh := stg_h_le L Λl hL hN1
  obtain ⟨hcap, hRτ, hRh⟩ := hs N L.I.h hNs hLh
  have hfrom := stg_from_mem L back hab
  have hdens := (arr_probe_density P Bs T pad Cf cf).choose_spec.2 F N (L.I.from' back) hS
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f (L.I.from' back)) := hdens.2.2.2
  haveI : IsProbabilityMeasure (productLaw F.E.f (L.I.from' back) N) := by
    rw [show productLaw F.E.f (L.I.from' back) N =
      Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw F.E.f (L.I.from' back)) from rfl]
    infer_instance
  let W : {e : K1Idx F N // K1Valid F N e} → (Fin (0 + 2) → Fin N) → Config N → Prop := fun e τ Z =>
    Fine F L back Z (ypos F L back Z) κ (e.1.2.2 : ℝ)
      (Icc L.I.b (L.I.b + min (C0 * k1Y N (e.1.1 : ℕ) / k1U N (e.1.2.1 : ℕ)) (L.T' - L.I.b))) (τ 0) (τ 1) ∧
    spd F L back Z (τ 0) (τ 1) ≤ 2 * k1U N (e.1.2.1 : ℕ)
  let M : {e : K1Idx F N // K1Valid F N e} → ℝ := fun e =>
    Mc * (N : ℝ) ^ 2 * k1Y N (e.1.1 : ℕ) * ((e.1.2.2 : ℝ)) ^ 2 * k1U N (e.1.2.1 : ℕ) ^ 3
  have hM : ∀ e : {e : K1Idx F N // K1Valid F N e}, 0 ≤ M e ∧ ∀ k : ℕ,
      productLaw F.E.f (L.I.from' back) N (stg_zbad (n := 0) (W e) k) ≤
        ENNReal.ofReal (M e ^ k / (k.factorial : ℝ)) := by
    intro e
    have hy0 : 0 < k1Y N (e.1.1 : ℕ) := by
      unfold k1Y; exact mul_pos (stg_rdir_pos N hN1) (by positivity)
    have hu0 : 0 < k1U N (e.1.2.1 : ℕ) := by
      unfold k1U; exact mul_pos (div_pos (stg_bf_pos N hN1) (by norm_num)) (by positivity)
    have hz0 : 0 < (e.1.2.2 : ℝ) := lt_of_lt_of_le (stg_eps_pos F N hN1) (stg_shell_ge F.E N _ e.1.2.2.2)
    have hu0' : scBf N / 4 ≤ k1U N (e.1.2.1 : ℕ) := by
      have h1 : (1 : ℝ) ≤ 2 ^ ((e.1.2.1 : ℕ) + 1) := one_le_pow₀ (by norm_num)
      unfold k1U
      exact le_mul_of_one_le_right (div_nonneg (stg_bf_pos N hN1).le (by norm_num)) h1
    have hM0 : 0 ≤ M e :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hMc.le (sq_nonneg _)) hy0.le) (sq_nonneg _))
        (pow_nonneg hu0.le 3)
    refine ⟨hM0, fun k => ?_⟩
    exact hprob F N L back hNp hS ha1 hab hbT hTθ (k1Y N (e.1.1 : ℕ)) (k1U N (e.1.2.1 : ℕ))
      (e.1.2.2 : ℝ) hy0 hu0 hz0 hu0' e.2.1 ⟨stg_shell_ge F.E N _ e.1.2.2.2, e.2.2.1⟩ e.2.2.2 k
  have hKy : ((k1Ky N : ℕ) : ℝ) ≤ (2 * (78393 * eta) + 2) * Real.log N :=
    tasm_dyadic_card N hN3 (78393 * eta) (by unfold eta; norm_num)
  have hKu : ((k1Ku N : ℕ) : ℝ) ≤ (2 * (3 + 90000 * eta) + 2) * Real.log N :=
    tasm_dyadic_card N hN3 (3 + 90000 * eta) (by unfold eta; norm_num)
  have hSh : ((shells F.E N).card : ℝ) ≤ 16 * Real.log N := by
    have h1 := pth_compare_card F hS.two hS.env.beta
    have h2 := tasm_logScale N hN3
    linarith [h2.2.2]
  have hcardeq : (Fintype.card {e : K1Idx F N // K1Valid F N e} : ℝ) ≤
      (k1Ky N : ℝ) * ((k1Ku N : ℝ) * ((shells F.E N).card : ℝ)) := by
    have h1 : Fintype.card {e : K1Idx F N // K1Valid F N e} ≤ Fintype.card (K1Idx F N) :=
      Fintype.card_subtype_le _
    have h2 : Fintype.card (K1Idx F N) = k1Ky N * (k1Ku N * (shells F.E N).card) := by
      simp [K1Idx, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    rw [h2] at h1
    exact_mod_cast h1
  have hL0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hLN : Real.log N ≤ N := (Real.log_le_sub_one_of_pos hN0).trans (by linarith)
  have hprodB : (k1Ky N : ℝ) * ((k1Ku N : ℝ) * ((shells F.E N).card : ℝ)) ≤
      Cι * (Real.log N) ^ 3 := by
    have hA : 0 ≤ 2 * (78393 * eta) + 2 := by unfold eta; norm_num
    have hB : 0 ≤ 2 * (3 + 90000 * eta) + 2 := by unfold eta; norm_num
    have hSh0 : (0 : ℝ) ≤ (shells F.E N).card := Nat.cast_nonneg _
    have hKu0 : (0 : ℝ) ≤ k1Ku N := Nat.cast_nonneg _
    calc (k1Ky N : ℝ) * ((k1Ku N : ℝ) * ((shells F.E N).card : ℝ))
        ≤ ((2 * (78393 * eta) + 2) * Real.log N) * ((2 * (3 + 90000 * eta) + 2) * Real.log N * (16 * Real.log N)) :=
          mul_le_mul hKy (mul_le_mul hKu hSh hSh0 (mul_nonneg hB hL0)) (mul_nonneg hKu0 hSh0)
            (mul_nonneg hA hL0)
      _ = Cι * (Real.log N) ^ 3 := by rw [hCιdef]; ring
  have hcard2 : (Fintype.card {e : K1Idx F N // K1Valid F N e} : ℝ) ≤ Cι * (Real.log N) ^ 3 :=
    hcardeq.trans hprodB
  have hcard1 : (Fintype.card {e : K1Idx F N // K1Valid F N e} : ℝ) ≤ (N : ℝ) ^ 4 := by
    refine hcard2.trans ?_
    calc Cι * (Real.log N) ^ 3 ≤ Cι * (N : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hLN 3) hCι0.le
      _ ≤ (N : ℝ) * (N : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hCιN (by positivity)
      _ = (N : ℝ) ^ 4 := by ring
  obtain ⟨G, hG, hZG⟩ := hcls N (productLaw F.E.f (L.I.from' back) N) hNc
    {e : K1Idx F N // K1Valid F N e} hcard1 hcard2 W M hM
  refine ⟨G, hG, ?_⟩
  intro Z hZ
  obtain ⟨O, hO, hcl1, -⟩ := hZG Z hZ
  have hp1 := (tut_log_le_p N hN1).2
  have hCC : Cc ≤ Cc * (Mc * 64 + 1) := le_mul_of_one_le_right hCc.le (by linarith)
  refine ⟨O, ?_, ?_⟩
  · calc (O.card : ℝ) ≤ Cc * (Real.log N) ^ mc * likelihoodScale N := hO
      _ ≤ Cc * (Mc * 64 + 1) * (Real.log N) ^ mc * likelihoodScale N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (pow_nonneg hL0 _)) (by linarith)
  intro y hy u hu z hz hzy 𝒮 h𝒮 D hD
  have hy0 : 0 < y := lt_of_lt_of_le (stg_rdir_pos N hN1) hy.1
  have hz_pos : 0 < z := lt_of_lt_of_le (stg_eps_pos F N hN1) hz.1
  have hu0 : 0 < u := lt_of_lt_of_le (div_pos (stg_bf_pos N hN1) (by norm_num)) hu.1
  obtain ⟨mi, hmi, hyl, hyu⟩ := stg_dy_index_y N hN3 y hy
  obtain ⟨mj, hmj, hul, huu⟩ := stg_dy_index_u N (by exact_mod_cast h16) u hu
  obtain ⟨z', hz', hz0', hzz1, hzz2, hzz3⟩ := tasm_shell F.E N hN1 z hz
  have hyy : k1Y N mi = 2 * (scRdir N * 2 ^ mi) := by unfold k1Y; ring
  have huu' : k1U N mj = 2 * (scBf N / 4 * 2 ^ mj) := by unfold k1U; ring
  have hvalid : K1Valid F N (⟨mi, hmi⟩, ⟨mj, hmj⟩, ⟨z', hz'⟩) := by
    refine ⟨?_, ?_, ?_⟩
    · show k1Y N mi ≤ 2 * scRf N
      linarith [hy.2, hyy, hyl]
    · show z' ≤ scRho N
      exact hzz3
    · show z' ≤ 2 * k1Y N mi
      have hyu' : y ≤ k1Y N mi := hyu
      linarith [hzz2, hzy, hyu']
  have hyy1 : y ≤ k1Y N mi := hyu
  have hyy2 : k1Y N mi ≤ 2 * y := by rw [hyy]; linarith [hyl]
  have huu1 : u ≤ k1U N mj := huu
  have huu2 : k1U N mj ≤ 2 * u := by rw [huu']; linarith [hul]
  have hWpair : ∀ τ ∈ 𝒮, Function.Injective τ ∧
      W ⟨(⟨mi, hmi⟩, ⟨mj, hmj⟩, ⟨z', hz'⟩), hvalid⟩ τ Z := by
    intro τ hτ
    obtain ⟨hinj, -, hu1, hu2, hpr, hFine⟩ := h𝒮 τ hτ
    obtain ⟨hne, hB2, t₂, ht₂, hf⟩ := hFine
    obtain ⟨t₁, ht₁, ht12, -⟩ := stg_bdy_time2 L back Z P Bs T pad Cf cf κ y z u hS hκ.le hz_pos.le hy0 hy.1
      ha1 hab hfrom.1 hfrom.2 hbT hTθ hL.len hcap hRτ hRh hu.1 (τ 0) (τ 1) hu1 hu2 hpr t₂ ht₂ hf
    have hmemσ : t₂ ∈ Icc L.I.b (L.I.b + min (C0 * k1Y N mi / k1U N mj) (L.T' - L.I.b)) :=
      ⟨ht₂.1, stg_k1_window κ y z u (k1Y N mi) (k1U N mj) C0 L.I.b L.T' t₁ t₂ hκ hC0def hz_pos hzy hyy1 hyy2
        huu1 huu2 hu0 ht₁.2 ht₂.1 ht₂.2 ht12⟩
    refine ⟨hinj, ⟨hne, hB2, t₂, hmemσ, le_trans hf (mul_le_mul_of_nonneg_left hzz1 hκ.le)⟩, ?_⟩
    show spd F L back Z (τ 0) (τ 1) ≤ 2 * k1U N mj
    linarith
  have hz'pos : 0 < z' := lt_of_lt_of_le hz0' hzz1
  have huu0 : 0 ≤ k1U N mj := by linarith
  have hcount := hcl1 ⟨(⟨mi, hmi⟩, ⟨mj, hmj⟩, ⟨z', hz'⟩), hvalid⟩ 𝒮 (fun τ hτ i => (h𝒮 τ hτ).2.1 i)
    (fun τ hτ => hWpair τ hτ) D hD
  have hA : k1Y N mi * z' ^ 2 ≤ 2 * y * (2 * z) ^ 2 :=
    mul_le_mul hyy2 (pow_le_pow_left₀ hz'pos.le hzz2 2) (sq_nonneg _) (by linarith)
  have hq : k1Y N mi * z' ^ 2 * k1U N mj ^ 3 ≤ 2 * y * (2 * z) ^ 2 * (2 * u) ^ 3 :=
    mul_le_mul hA (pow_le_pow_left₀ huu0 huu2 3) (pow_nonneg huu0 3) (mul_nonneg (by linarith) (sq_nonneg _))
  have hMN : 0 ≤ Mc * (N : ℝ) ^ 2 := mul_nonneg hMc.le (sq_nonneg _)
  have hMe : M ⟨(⟨mi, hmi⟩, ⟨mj, hmj⟩, ⟨z', hz'⟩), hvalid⟩ ≤
      Mc * (N : ℝ) ^ 2 * (2 * y * (2 * z) ^ 2 * (2 * u) ^ 3) := by
    show Mc * (N : ℝ) ^ 2 * k1Y N mi * z' ^ 2 * k1U N mj ^ 3 ≤ _
    calc Mc * (N : ℝ) ^ 2 * k1Y N mi * z' ^ 2 * k1U N mj ^ 3
        = Mc * (N : ℝ) ^ 2 * (k1Y N mi * z' ^ 2 * k1U N mj ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hMN
  have hfinal : (𝒮.card : ℝ) ≤ Cc * (Mc * (N : ℝ) ^ 2 * (2 * y * (2 * z) ^ 2 * (2 * u) ^ 3)) * D :=
    hcount.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMe hCc.le) (Nat.cast_nonneg _))
  refine hfinal.trans ?_
  have hX : 0 ≤ (N : ℝ) ^ 2 * y * z * z * u ^ 3 * D :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (N : ℝ)) hy0.le) hz_pos.le) hz_pos.le)
      (pow_nonneg hu0.le 3) |> fun h => mul_nonneg h (Nat.cast_nonneg _)
  have e1 : Cc * (Mc * (N : ℝ) ^ 2 * (2 * y * (2 * z) ^ 2 * (2 * u) ^ 3)) * D =
      Cc * Mc * 64 * ((N : ℝ) ^ 2 * y * z * z * u ^ 3 * D) := by ring
  have e2 : Cc * (Mc * 64 + 1) * (N : ℝ) ^ 2 * y * z * z * u ^ 3 * D =
      Cc * Mc * 64 * ((N : ℝ) ^ 2 * y * z * z * u ^ 3 * D) + Cc * ((N : ℝ) ^ 2 * y * z * z * u ^ 3 * D) := by
    ring
  rw [e1, e2]
  linarith [mul_nonneg hCc.le hX]

end ChaosF.Proofs
