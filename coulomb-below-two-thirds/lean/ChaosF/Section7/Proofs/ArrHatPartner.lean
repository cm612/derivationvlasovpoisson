module

public import ChaosF.Section7.Proofs.MktPartner
public import ChaosF.Section7.Proofs.ArrHatFinal

/-! # Summing the translated fine-partner prices over dyadic classes -/

@[expose] public section
namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

/-- The count of translated fine partners at each past radius and speed. -/
def arr_hat_PartnerCount (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (χ : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ,
    ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → (∃ R, OutRestart P F L R) →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ)^8 →
        (Fintype.card ι : ℝ) ≤ 196 * (Real.log N)^2 →
      ∀ (u r : ι → ℝ), (∀ e, scBf N/4 ≤ u e) → (∀ e, scRdir N ≤ r e) →
      F.OffGood N L.I.a a fun Zh ξ =>
        let Z := shift Zh ξ
        ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
        ∀ e, ∀ z ∈ shells F.E N, z ≤ scRho N → ∀ A : Finset (Fin 2 → Fin N),
          (∀ τ ∈ A, ∀ i, τ i ∉ O) →
          (∀ τ ∈ A, Function.Injective τ ∧ u e ≤ spd F L false Z (τ 0) (τ 1) ∧
            spd F L false Z (τ 0) (τ 1) ≤ 2 * u e ∧
            L.I.pr F.E false (Z (τ 0)) (Z (τ 1)) ≤ r e ∧
            Fine F L false Z (arr_hat_y F L χ Zh Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1)) →
          ∀ D : ℕ, (∀ v, (A.filter fun τ => ∃ i, τ i = v).card ≤ D) →
            (A.card : ℝ) ≤ C * (N : ℝ)^2 * r e * z^2 * (u e)^3 * D

/-- Translated fine-pair degree from the coarse component bound. -/
theorem arr_hat_partner_degree {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (C₀ : ℝ) (m₀ : ℕ) (S S' : Finset (Fin N)) (hSS : S ⊆ S')
    (hCo : F.Coarse L.I.a Z 20 (C₀ * logScale N ^ m₀) S') (𝒮 : Finset (Fin 2 → Fin N))
    (h𝒮 : ∀ τ ∈ 𝒮, τ 0 ∈ S ∧ τ 1 ∈ S)
    (hadj : ∀ τ ∈ 𝒮, τ 1 ∈ F.ccomp L.I.a Z 20 (τ 0) ∧ τ 0 ∈ F.ccomp L.I.a Z 20 (τ 1))
    (v : Fin N) : (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ 2 * ⌈C₀ * logScale N ^ m₀⌉₊ := by
  have hc : ∀ x ∈ S, (F.ccomp L.I.a Z 20 x).card ≤ ⌈C₀ * logScale N ^ m₀⌉₊ := fun x hx => by
    have : ((F.ccomp L.I.a Z 20 x).card : ℝ) ≤ (⌈C₀ * logScale N ^ m₀⌉₊ : ℝ) :=
      (hCo.comp x (hSS hx)).trans (Nat.le_ceil _)
    exact_mod_cast this
  have h1 : ∀ k k' : Fin 2, (∀ τ ∈ 𝒮, τ k = v → τ k' ∈ F.ccomp L.I.a Z 20 v ∧ v ∈ S) →
      (∀ a b : Fin 2 → Fin N, a k = v → b k = v → a k' = b k' → a = b) →
      (𝒮.filter fun τ => τ k = v).card ≤ ⌈C₀ * logScale N ^ m₀⌉₊ := by
    intro k k' hm hinj
    by_cases hv : v ∈ S
    · refine le_trans (Finset.card_le_card_of_injOn (fun τ => τ k') (fun τ hτ => ?_) (fun a ha b hb hab => ?_))
        (hc v hv)
      · have := Finset.mem_filter.1 hτ
        exact (hm τ this.1 this.2).1
      · exact hinj a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2 hab
    · have : (𝒮.filter fun τ => τ k = v) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun τ hτ h => hv (hm τ hτ h).2
      rw [this]; simp
  have h0 := h1 0 1 (fun τ hτ h => ⟨h ▸ (hadj τ hτ).1, h ▸ (h𝒮 τ hτ).1⟩) (fun a b ha hb hab => by
    funext i
    fin_cases i
    exacts [ha.trans hb.symm, hab])
  have h2 := h1 1 0 (fun τ hτ h => ⟨h ▸ (hadj τ hτ).2, h ▸ (h𝒮 τ hτ).2⟩) (fun a b ha hb hab => by
    funext i
    fin_cases i
    exacts [hab, ha.trans hb.symm])
  have hsub : (𝒮.filter fun τ => ∃ i, τ i = v) ⊆ (𝒮.filter fun τ => τ 0 = v) ∪ (𝒮.filter fun τ => τ 1 = v) := by
    intro τ hτ
    obtain ⟨hτ, i, hi⟩ := Finset.mem_filter.1 hτ
    refine Finset.mem_union.2 ?_
    fin_cases i
    · exact Or.inl (Finset.mem_filter.2 ⟨hτ, hi⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨hτ, hi⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega


set_option maxHeartbeats 600000 in
/-- The partner clause follows from translated pair counts at the past radius, and the coarse degree. -/
theorem arr_hat_partner_of_count (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) (hcount : arr_hat_PartnerCount P Bs T pad Cf cf κ χ)
    (hadj : arr_hat_Adj P Bs T pad Cf cf κ χ) :
    arr_hat_Base P Bs T pad Cf cf a χ fun F L Z y _ Λ₁ _ S₀ S => ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
      ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir L.nn ≤ L.I.pr F.E false (Z i) (Z j)),
        Uw F L false Z y κ z (Icc L.I.b L.T') i j * bn F L false Z S₀ i j ≤ Λ₁ * (L.nn * scRho L.nn * charge L.nn) := by
  have hκ0 : 0 < κ := by linarith
  intro Cl ml Ct mt C₀ m₀ hC₀
  obtain ⟨Cb, hCb, mb, N₁, hbd⟩ := hcount (a+1+1) (by linarith)
  obtain ⟨Cj, hCj, mj, N₃, hAdj⟩ := hadj (a+1+1) (by linarith)
  obtain ⟨N₂, hsc⟩ := stg_pair_scales P Bs T pad Cf cf κ
  let K0 : ℝ := 196 * (8 * Cb) * 16 * (2 * (C₀ + 1))
  have hK00 : 0 < K0 := by unfold K0; positivity
  let m := mb + mj + 6 + m₀
  refine ⟨Cb + Cj + K0, 1, by positivity, one_pos, m, N₁ + N₂ + N₃ + 3, ?_⟩
  intro F N L hN hS hout
  have hL := hout.1
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast h3
  obtain ⟨hτpad, hsm, hlog, hκρ⟩ := hsc F N _ (by omega) hS
  obtain ⟨hL1, hlogL, -⟩ := tasm_logScale N h3
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hbf : 0 < scBf N := Real.rpow_pos_of_pos hN0 _
  have hq : charge N = (N : ℝ)⁻¹ := rfl
  have hq0 : 0 < charge N := by rw [hq]; positivity
  have hqN : charge N * (N : ℝ) = 1 := by rw [hq]; field_simp
  obtain ⟨Rd, hRd⟩ : ∃ Rd : ℝ, Rd = scRdir N := ⟨_, rfl⟩
  have hRd0 : 0 < Rd := by rw [hRd]; exact stg_rdir_pos N (by omega)
  -- the classes
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈2 * (6 : ℝ) * Real.log N⌉₊ + 1 := ⟨_, rfl⟩
  have hKL : (K : ℝ) ≤ 14 * Real.log N := by
    rw [hK]
    refine (tasm_dyadic_card N h3 6 (by norm_num)).trans_eq ?_
    norm_num
  obtain ⟨uu, huu⟩ : ∃ uu : Fin K × Fin K → ℝ, uu = fun e => scBf N / 4 * 2 ^ (e.2 : ℕ) := ⟨_, rfl⟩
  obtain ⟨yl, hyl⟩ : ∃ yl : Fin K × Fin K → ℝ, yl = fun e => Rd * 2 ^ (e.1 : ℕ) := ⟨_, rfl⟩
  have huulo : ∀ e, scBf N / 4 ≤ uu e := fun e => by
    rw [huu]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have huu0 : ∀ e, 0 < uu e := fun e => lt_of_lt_of_le (by positivity) (huulo e)
  have hyllo : ∀ e, Rd ≤ yl e := fun e => by
    rw [hyl]
    exact le_mul_of_one_le_right hRd0.le (one_le_pow₀ (by norm_num))
  have hyl0 : ∀ e, 0 < yl e := fun e => hRd0.trans_le (hyllo e)
  have hcard : Fintype.card (Fin K × Fin K) = K * K := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hcardlog : ((Fintype.card (Fin K × Fin K) : ℕ) : ℝ) ≤ 196 * Real.log N ^ 2 := by
    rw [hcard, Nat.cast_mul]
    refine (mul_le_mul hKL hKL (Nat.cast_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have hcardN : ((Fintype.card (Fin K × Fin K) : ℕ) : ℝ) ≤ (N : ℝ) ^ 8 := by
    refine hcardlog.trans ?_
    have h1 : Real.log N ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hlog0 (Real.log_le_self hN0.le) 2
    have h2 : (196 : ℝ) ≤ (N : ℝ) ^ 6 :=
      (show (196 : ℝ) ≤ 3 ^ 6 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hN3 6)
    rw [show (N : ℝ) ^ 8 = N ^ 6 * N ^ 2 by ring]
    exact mul_le_mul h2 h1 (sq_nonneg _) (pow_nonneg hN0.le _)
  have hB := hbd F N L (by omega) hS ⟨_, hout⟩ (Fin K × Fin K) hcardN hcardlog uu
    (fun e => 2 * yl e) huulo (fun e => by rw [← hRd]; linarith [hyllo e, hyl0 e])
  have hA := hAdj F N L (by omega) hS ⟨_, hout⟩
  have hp1 := (tut_log_le_p N (by omega)).2
  have hp0 := zero_le_one.trans hp1
  refine arr_hat_mono (arr_hat_inter (a := a+1) hp1 hB hA) ?_
  intro Zh ξ hh
  let Z := shift Zh ξ
  let y := arr_hat_y F L χ Zh Z
  obtain ⟨⟨O1, hO1, hc1⟩, O2, hO2, hAdjZ⟩ := hh
  dsimp only
  intro S₀ hpr _
  refine ⟨O1 ∪ O2, ?_, fun S S' hSS₀ hSO hSS hCo Λ₁ hΛ₁ => ?_⟩
  · have hu : ((O1 ∪ O2).card : ℝ) ≤ (O1.card : ℝ) + (O2.card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have hm1 : mb ≤ m := by unfold m; omega
    have hm2 : mj ≤ m := by unfold m; omega
    have h1 := hO1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hm1) hCb.le) hp0)
    have h2 := hO2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hm2) hCj.le) hp0)
    have h4 : 0 ≤ K0 * logScale N ^ m * likelihoodScale N := by positivity
    rw [add_mul, add_mul, add_mul, add_mul]
    linarith only [hu, h1, h2, h4]
  intro z hz
  change ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E false (Z i) (Z j)),
      Uw F L false Z y κ z (Icc L.I.b L.T') i j * bn F L false Z S₀ i j ≤
    Λ₁ * ((N : ℝ) * scRho N * charge N)
  obtain ⟨z', hz', hz0, hzz, hz'z, hz'ρ⟩ := tasm_shell F.E N (by omega) z hz
  have hz'0 : 0 < z' := hz0.trans_le hzz
  have hz'I : z' ∈ Icc (F.E.ε N) (scRho N) := ⟨hz.1.trans hzz, hz'ρ⟩
  have hspeed : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2 := fun i hi => hpr.speed i (hSS₀ hi)
  have hSO1 : ∀ i ∈ S, i ∉ O1 := fun i hi h => hSO i hi (Finset.mem_union_left _ h)
  have hSO2 : ∀ i ∈ S, i ∉ O2 := fun i hi h => hSO i hi (Finset.mem_union_right _ h)

  -- Each class has one past radius and one speed band.
  let A (e : Fin K × Fin K) : Finset (Fin 2 → Fin N) := Finset.univ.filter fun τ =>
    Function.Injective τ ∧ τ 0 ∈ S ∧ τ 1 ∈ S ∧ uu e ≤ spd F L false Z (τ 0) (τ 1) ∧
    spd F L false Z (τ 0) (τ 1) ≤ 2 * uu e ∧ L.I.pr F.E false (Z (τ 0)) (Z (τ 1)) ≤ 2 * yl e ∧
    Fine F L false Z y κ z' (Icc L.I.b L.T') (τ 0) (τ 1)
  have hmem e τ (ht : τ ∈ A e) := (Finset.mem_filter.1 ht).2
  obtain ⟨W, hW⟩ : ∃ W : Fin K × Fin K → ℝ, W = fun e => 4 * charge N ^ 2 / (z' * yl e * uu e) := ⟨_, rfl⟩
  have hW0 : ∀ e, 0 ≤ W e := fun e => by
    have := hyl0 e
    have := huu0 e
    rw [hW]
    positivity
  -- the sum is split into the classes
  have hsum : ∑ i ∈ S, ∑ j ∈ S.erase i, (if scRdir N ≤ L.I.pr F.E false (Z i) (Z j) then
        Uw F L false Z y κ z (Icc L.I.b L.T') i j * bn F L false Z S₀ i j else 0) ≤
      ∑ e : Fin K × Fin K, W e * ((A e).card : ℝ) := by
    have hsh : ∀ i j, Fine F L false Z y κ z (Icc L.I.b L.T') i j →
        Fine F L false Z y κ z' (Icc L.I.b L.T') i j := fun i j =>
      (tut_shell_fine F N L false Z κ hκ0.le y z z' hz0 (Icc L.I.b L.T') hzz hz'z i j).1
    refine stg_pair_sum S
      (fun i j => scRdir N ≤ L.I.pr F.E false (Z i) (Z j) ∧
        Fine F L false Z y κ z (Icc L.I.b L.T') i j ∧ S7.Ne F L false Z S₀ i j) _
      A W hW0
      (fun i hi j hj hne hp => ?_) (fun i hi j hj hne hp => ?_)
    · obtain ⟨hp, hf0, hn⟩ := hp
      have hf := hsh i j hf0
      have hij : i ≠ j := hf.1
      have hinj : Function.Injective (![i, j] : Fin 2 → Fin N) := by
        intro x y' hxy
        fin_cases x <;> fin_cases y' <;> first
          | rfl
          | exact absurd hxy hij
          | exact absurd hxy.symm hij
      obtain ⟨hsp1, hsp2, hsp3⟩ := stg_pair_speed F L false Z P Bs T pad Cf cf κ z' hS hτpad hsm hlog _ _ i j
        (hspeed i hi) (hspeed j hj) hf h3
      have hpr0 : 0 < L.I.pr F.E false (Z i) (Z j) := hRd0.trans_le (hRd ▸ hp)
      have hprN : L.I.pr F.E false (Z i) (Z j) ≤ (N : ℝ)^3 := by
        have hh : L.I.pr F.E false (Z i) (Z j) ≤ dPlus L.I.h N := hn.2.2.2
        rw [hout.2.1.1] at hh
        have hd : dPlus (sch1 N) N ≤ 1 := by
          unfold dPlus sch1 powScale
          apply Real.rpow_le_one_of_one_le_of_nonpos _ (by norm_num)
          conv_rhs => lhs; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hN0]
          exact Real.one_le_rpow hN1 (by norm_num [eta])
        exact hh.trans (hd.trans (one_le_pow₀ hN1))
      have h6 : (N : ℝ) ^ (6 : ℝ) = (N : ℝ) ^ 6 := by
        rw [← Real.rpow_natCast (N : ℝ) 6]
        norm_num
      have hm1 : (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (6 : ℝ) = (N : ℝ) ^ 5 := by
        rw [← Real.rpow_add hN0, ← Real.rpow_natCast (N : ℝ) 5]
        norm_num
      have h16 : 16 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 5 := by
        rw [show (N : ℝ) ^ 5 = N ^ 3 * N ^ 2 by ring]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact (show (16 : ℝ) ≤ 3 ^ 3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hN3 3)
      -- the class of the relative speed
      have hlo : scBf N / 4 ≤ spd F L false Z i j := by linarith
      have hup : spd F L false Z i j ≤ scBf N / 4 * (N : ℝ) ^ (6 : ℝ) := by
        refine hsp2.trans ?_
        have h2 : Real.log N ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hlog0 (Real.log_le_self hN0.le) 2
        have h4 : (N : ℝ) ^ (-1 : ℝ) ≤ scBf N := by
          have e : scBf N = (N : ℝ) ^ ((-90000 : ℝ) * eta) := by
            rw [scBf, stg_powScale_eq]
            norm_num
          rw [e]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
        have h5 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hN0.le (6 : ℝ))
        rw [hm1] at h5
        linarith
      obtain ⟨f, hfK, hf1, hf2⟩ := tasm_dyadic N h3 6 (scBf N / 4) (spd F L false Z i j) (by positivity) hlo hup
      rw [← hK] at hfK
      -- the class of the predictor distance
      have hRdN : (N : ℝ) ^ 3 ≤ Rd * (N : ℝ) ^ (6 : ℝ) := by
        have h4 : (N : ℝ) ^ (-1 : ℝ) ≤ Rd := by
          rw [hRd, stg_scRdir_eq N hN0]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
        have h5 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hN0.le (6 : ℝ))
        rw [hm1] at h5
        exact (pow_le_pow_right₀ hN1 (by norm_num)).trans h5
      obtain ⟨g, hgK, hg1, hg2⟩ := tasm_dyadic N h3 6 Rd (L.I.pr F.E false (Z i) (Z j)) hRd0 (hRd ▸ hp)
        (hprN.trans hRdN)
      rw [← hK] at hgK
      obtain ⟨e, he⟩ : ∃ e : Fin K × Fin K, e = (⟨g, hgK⟩, ⟨f, hfK⟩) := ⟨_, rfl⟩
      have hue : uu e = scBf N / 4 * 2 ^ f := by rw [huu, he]
      have hye : yl e = Rd * 2 ^ g := by rw [hyl, he]
      have h1u : uu e ≤ spd F L false Z i j := hue ▸ hf1
      have h2u : spd F L false Z i j ≤ 2 * uu e := by
        rw [hue]
        exact hf2.trans (le_of_eq (by rw [pow_succ]; ring))
      have h1y : yl e ≤ L.I.pr F.E false (Z i) (Z j) := hye ▸ hg1
      have h2y : L.I.pr F.E false (Z i) (Z j) ≤ 2 * yl e := by
        rw [hye]
        exact hg2.trans (le_of_eq (by rw [pow_succ]; ring))
      obtain ⟨hv1, hv2⟩ := hsp3 _ (huulo e) h1u h2u
      have hweight : Uw F L false Z y κ z (Icc L.I.b L.T') i j * bn F L false Z S₀ i j ≤ W e := by
        have hb0 : 0 ≤ charge N / (L.I.pr F.E false (Z i) (Z j) * L.I.pu F.E false (Z i) (Z j)) :=
          div_nonneg hq0.le (mul_nonneg hpr0.le ((norm_nonneg _).trans (le_max_left _ _)))
        rw [hW]
        refine mkp_weight (charge N) z z' (L.I.pr F.E false (Z i) (Z j)) (L.I.pu F.E false (Z i) (Z j))
          ‖(Z i).2 - (Z j).2‖ (uu e) (yl e) _ _ hq0.le hz0 hz'z hz'0 (hyl0 e) (huu0 e) h1y hv1
          (le_max_left _ _) ?_ ?_ ?_
        · unfold Uw
          rw [ite_eq_left hf0]
        · simpa only [bn, ite_eq_left hn, Step.pb] using hb0
        · simp only [bn, ite_eq_left hn]; exact le_rfl
      exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, hinj, hi, hj, h1u, h2u, h2y, hf⟩,
        by rw [ite_eq_left hp]; exact hweight⟩
    · split_ifs with h
      · by_cases hf : Fine F L false Z y κ z (Icc L.I.b L.T') i j
        · have hn : ¬ S7.Ne F L false Z S₀ i j := fun hn => hp ⟨h, hf, hn⟩
          simp only [bn, ite_eq_right hn, mul_zero]
        · simp only [Uw, ite_eq_right hf, zero_mul]
      · rfl
  -- each class
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ⌈C₀ * logScale N ^ m₀⌉₊ := ⟨_, rfl⟩
  have hdle : ((2 * d : ℕ) : ℝ) ≤ 2 * (C₀ + 1) * logScale N ^ m₀ := by
    have h3'' := (Nat.ceil_lt_add_one (mul_nonneg hC₀.le (pow_nonneg hL0 m₀))).le
    have h4'' : 1 ≤ logScale N ^ m₀ := one_le_pow₀ hL1
    have : (d : ℝ) ≤ (C₀ + 1) * logScale N ^ m₀ := by rw [hd]; linarith
    push_cast
    linarith
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = 8 * Cb * scRho N * (16 * logScale N ^ 4) *
      (2 * (C₀ + 1) * logScale N ^ m₀) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ scRho N := Real.rpow_nonneg hN0.le _
  have hV0 : 0 ≤ V := by
    rw [hV]
    have := pow_nonneg hL0 m₀
    positivity
  have harith : ∀ (e) (C c : ℝ), 0 ≤ C → C ≤ Cb → uu e ≤ 4 * logScale N ^ 2 →
      c ≤ C * (N : ℝ) ^ 2 * (2 * yl e) * z' ^ 2 * uu e ^ 3 * ((2 * d : ℕ) : ℝ) → W e * c ≤ V := by
    intro e C c hC0 hC hu4 hc
    refine (mkp_class_arith C (charge N) N z' (yl e) (uu e) _ (W e) c hqN hz'0 (hyl0 e) (huu0 e)
      (by rw [hW]) hc).trans ?_
    rw [hV]
    have hu2 : uu e ^ 2 ≤ 16 * logScale N ^ 4 :=
      (pow_le_pow_left₀ (huu0 e).le hu4 2).trans (le_of_eq (by ring))
    have h1 : 8 * C * z' ≤ 8 * Cb * scRho N :=
      mul_le_mul (by linarith) hz'ρ hz'0.le (by positivity)
    exact mul_le_mul (mul_le_mul h1 hu2 (sq_nonneg _) (by positivity)) hdle (Nat.cast_nonneg _)
      (by positivity)
  have hclass : ∀ e ∈ Finset.univ, W e * ((A e).card : ℝ) ≤ V := by
    intro e _
    rcases Finset.eq_empty_or_nonempty (A e) with h | ⟨τ₀, hτ₀⟩
    · rw [h, Finset.card_empty, Nat.cast_zero, mul_zero]
      exact hV0
    obtain ⟨-, h00, h01, hu1, -, -, hf0⟩ := hmem e τ₀ hτ₀
    have hu4 : uu e ≤ 4 * logScale N ^ 2 := hu1.trans ((stg_pair_speed F L false Z P Bs T pad Cf cf κ z'
      hS hτpad hsm hlog _ _ _ _ (hspeed _ h00) (hspeed _ h01) hf0 h3).2.1.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlogL 2) (by norm_num)))
    have hc := hc1 e z' hz' hz'ρ (A e) (fun τ hτ => by
        obtain ⟨-, hi, hj, -⟩ := hmem e τ hτ
        exact Fin.forall_fin_two.2 ⟨hSO1 _ hi, hSO1 _ hj⟩)
      (fun τ hτ => by
        obtain ⟨hinj, _, _, hr⟩ := hmem e τ hτ
        exact ⟨hinj, hr⟩) (2*d)
      (fun v => hd ▸ arr_hat_partner_degree F L Z C₀ m₀ S S' hSS hCo (A e)
        (fun τ hτ => ⟨(hmem e τ hτ).2.1, (hmem e τ hτ).2.2.1⟩)
        (fun τ hτ => by
          obtain ⟨-, hi, hj, -, -, -, hf⟩ := hmem e τ hτ
          exact hAdjZ z' hz'ρ (τ 0) (hSO2 _ hi) (τ 1) (hSO2 _ hj) hf) v)
    exact harith e Cb _ hCb.le le_rfl hu4 hc
  have htot := hsum.trans (Finset.sum_le_sum hclass)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
  refine le_trans (le_of_eq ?_) (htot.trans ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  have e0 : (N : ℝ) * scRho N * charge N = scRho N := by
    linear_combination scRho N * hqN
  rw [e0]
  have hkk : (Fintype.card (Fin K × Fin K) : ℝ) ≤ 196 * logScale N ^ 2 :=
    hcardlog.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlogL 2) (by norm_num))
  refine (mul_le_mul_of_nonneg_right hkk hV0).trans ?_
  have e1 : (196 * logScale N ^ 2) * V = K0 * logScale N ^ (6 + m₀) * scRho N := by
    rw [hV, pow_add]
    unfold K0
    ring
  rw [e1]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hΛ₁) hρ0
  exact mul_le_mul (by linarith) (pow_le_pow_right₀ hL1 (by unfold m; omega)) (pow_nonneg hL0 _) (by positivity)

end ChaosF.Proofs
