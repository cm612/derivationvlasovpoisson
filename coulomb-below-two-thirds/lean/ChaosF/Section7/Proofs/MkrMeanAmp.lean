module

public import ChaosF.Section7.Proofs.MkrMeanTool
public import ChaosF.Section7.Proofs.MkrMeanGate
public import ChaosF.Section7.Proofs.MkrMeanMarker
public import ChaosF.Section7.Proofs.SignedIncrRowDensity
public import ChaosF.Section7.Proofs.SignedIncrMarkerSupport
public import ChaosF.Section6.Proofs.PairCap
public import ChaosF.Section7.Proofs.PthExcessLocal
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! The smooth approximation of multiplier times marker in the launch offset of `i`. -/

@[expose] public section

namespace ChaosF.S7

open Set Metric MeasureTheory ChaosF.Proofs S6
open CoulombCutoff (Pos)
open scoped ContDiff NNReal

attribute [local irreducible] gz scRf scTau Pred.Lrow Pred.Bw Pred.mult Pred.mark in
set_option maxHeartbeats 800000 in
/-- The exact product of multiplier and marker and its smooth approximation. -/
theorem mkr_amp (P : Prof) (hP : P.Ok) (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ K₀ K₁ : ℝ, 0 ≤ K₀ ∧ 1 ≤ K₁ ∧ ∀ (F : Pred) (N : ℕ) (s : ℝ) (Bs : ℕ → ℝ) (T pad cf : ℝ),
      F.Setup s P Bs T pad Cf cf N → MkrScales Cf K₀ N → 0 < scTau N →
      4 * scRf N ≤ 2 * scYf N → 4 * scRf N ≤ 2 * scYv N → 4 * scRf N ≤ 2 * scUv N →
      ∀ (Zh : Config N) (ξ₀ : Fin N → Pos), (∀ l, ‖ξ₀ l‖ ≤ 1) → ∀ i j : Fin N, i ≠ j →
      ∀ (A Λ : ℝ) (S : Finset (Fin N)), F.Coarse s Zh A Λ S → i ∈ S → j ∈ S → 1 ≤ Λ → 20 ≤ A →
      ∀ ζ : Fin N → Pos, (∀ l, ‖ζ l‖ ≤ 1) → 0 < F.mult s (shift Zh ζ) i j →
      ∀ (E : ℝ → ℝ), (∀ t, E t ∈ Icc (0:ℝ) 1) → ∀ H : ℝ, 0 ≤ H → (∀ t ∈ Icc F.α F.θ, E t ≠ 0 → |t - s| ≤ H) →
      ∃ Wt : Pos → ℝ, ContDiff ℝ ∞ Wt ∧ (∀ x, 0 ≤ Wt x ∧ Wt x ≤ 1) ∧
        (∀ x : Pos, ‖x‖ < 3 → ∀ m ≤ 8, ‖iteratedFDeriv ℝ m Wt x‖ ≤ K₁ * Λ ^ 80) ∧
        (∀ x : Pos, ‖x‖ ≤ 1 →
          let Z := Function.update (shift Zh ξ₀) i ((Zh i).1 - scRf N • x, (Zh i).2)
          |F.mult s Z i j * F.mark s Z E i j - Wt x| ≤ K₁ * Λ ^ 2 * (scRf N + H ^ 2)) := by
  obtain ⟨CR, K₀, hCR, hK₀, hrow⟩ := mkr_row P hP Cf hCf
  obtain ⟨Cm, hCm, hmark⟩ := mkr_marker P hP
  obtain ⟨Lr, _, hL⟩ := pth_excess_lip P hP
  set L : ℝ≥0 := Real.toNNReal Lr with hLd
  choose Cχ hCχ using fun j => mkr_radial_jets hP.χ j
  set G := ∑ j ∈ Finset.range 9, Cχ j with hGd
  have hCχ0 : ∀ j, 0 ≤ Cχ j := fun j => (norm_nonneg _).trans (hCχ j 0)
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun j _ => hCχ0 j
  have hG : ∀ j ≤ 8, ∀ t, ‖iteratedFDeriv ℝ j P.χ t‖ ≤ G := fun j hj t => (hCχ j t).trans
    (Finset.single_le_sum (f := Cχ) (fun j _ => hCχ0 j) (Finset.mem_range.mpr (by omega)))
  have hχs : ContDiff ℝ ∞ P.χ := hP.χ.smooth
  have hχlip : ∀ a b : ℝ, |P.χ a - P.χ b| ≤ G * |a - b| := by
    intro a b
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (f := P.χ) (C := G)
      (fun z _ => (hχs.differentiable (by simp)) z) (fun z _ => by
        rw [← norm_iteratedFDeriv_one]; exact hG 1 (by norm_num) z) convex_univ (mem_univ b) (mem_univ a)
    simpa [Real.norm_eq_abs] using this
  set q := CR * 125000 + 1 with hq
  have hq1 : (1:ℝ) ≤ q := le_add_of_nonneg_left (by positivity)
  set Ka := 256 * 40320 * G * q ^ 8 with hKa
  have hKa0 : 0 ≤ Ka := by positivity
  set K₂ := (1 + 256 * (Ka * q)) with hK₂
  set K₃ := (1 + 256 * Cm) with hK₃
  have hK₂1 : (1:ℝ) ≤ K₂ := le_add_of_nonneg_right (by positivity)
  have hK₃1 : (1:ℝ) ≤ K₃ := le_add_of_nonneg_right (by positivity)
  set E₁ := G * CR * 125000 with hE₁
  set E₂ := 16 * (L:ℝ) * Cf with hE₂
  have hE₁0 : 0 ≤ E₁ := by positivity
  have hE₂0 : 0 ≤ E₂ := by positivity
  set K₁ := 256 * K₂ ^ 8 * K₃ ^ 8 + E₁ + E₂ + 1 with hK₁
  have hbig : 0 ≤ 256 * K₂ ^ 8 * K₃ ^ 8 := by positivity
  have hK₁a : 1 ≤ K₁ := le_add_of_nonneg_left (add_nonneg (add_nonneg hbig hE₁0) hE₂0)
  have hK₁b : E₁ ≤ K₁ := (le_add_of_nonneg_left hbig).trans
    ((le_add_of_nonneg_right hE₂0).trans (le_add_of_nonneg_right zero_le_one))
  have hK₁c : E₂ ≤ K₁ := (le_add_of_nonneg_left (add_nonneg hbig hE₁0)).trans (le_add_of_nonneg_right zero_le_one)
  have hK₁d : 256 * K₂ ^ 8 * K₃ ^ 8 ≤ K₁ := (le_add_of_nonneg_right hE₁0).trans
    ((le_add_of_nonneg_right hE₂0).trans (le_add_of_nonneg_right zero_le_one))
  have hK₂0 : 0 ≤ K₂ := zero_le_one.trans hK₂1
  have hK₃0 : 0 ≤ K₃ := zero_le_one.trans hK₃1
  clear_value K₁ E₁ E₂ K₂ K₃ Ka q G
  refine ⟨K₀, K₁, hK₀, hK₁a, ?_⟩
  intro F N s Bs T pad cf h hs hτ hf hy hu Zh ξ₀ hξ₀ i j hij A Λ S hS hi hj hΛ hA ζ hζ hm E hE H hH hwin
  have hFP : F.P = P := h.prof
  have hFPok : F.P.Ok := hFP ▸ hP
  have hR := hs.R0
  set R := scRf N with hRd
  have hαθ : F.α ≤ F.θ := h.ok.order
  have le_inf : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ ∞ := fun k => WithTop.coe_le_coe.mpr (le_top : (k:ℕ∞) ≤ ⊤)
  set I := (Finset.univ.erase i).erase j with hI
  have hIk : ∀ k ∈ I, i ≠ k ∧ j ≠ k := by
    intro k hk
    rw [hI, Finset.mem_erase, Finset.mem_erase] at hk
    exact ⟨Ne.symm hk.2.1, Ne.symm hk.1⟩
  -- the coarse rows
  have hgz : 0 < gz 2 N := by
    have hN : 0 < (N:ℝ) := by
      have := h.two
      exact_mod_cast (show 0 < N by omega)
    unfold gz
    exact Real.rpow_pos_of_pos hN _
  set d : Fin N → ℝ := fun k => gz 2 N * F.Bw s Zh (Icc F.α F.θ) i k with hd
  have hBw0 : ∀ k, 0 ≤ F.Bw s Zh (Icc F.α F.θ) i k := by
    intro k
    unfold Pred.Bw
    refine mul_nonneg (mul_nonneg (by unfold charge; positivity) hs.τ0) ?_
    refine setIntegral_nonneg measurableSet_Icc fun u _ => ?_
    positivity
  have hd0 : ∀ k, 0 ≤ d k := fun k => mul_nonneg hgz.le (hBw0 k)
  have hrowsum : (∑ k ∈ I, F.Bw s Zh (Icc F.α F.θ) i k) ≤ 125000 / gz 2 N * Λ :=
    signed_incr_coarse_row_sum s Zh ζ P Bs T pad Cf cf A Λ h hFPok S hS i j hi hs.hexp hζ hR hτ hf hy hu hm
  have hdsum : ∑ k ∈ I, d k ≤ 125000 * Λ := by
    simp only [hd]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hrowsum hgz.le).trans_eq ?_
    field_simp
  -- the rows of `i`
  have hex : ∀ k ∈ I, ∃ Lt : Pos → ℝ, ContDiff ℝ ∞ Lt ∧ (∀ x, 0 ≤ Lt x) ∧
      (∀ x : Pos, ‖x‖ < 3 → ∀ m, 1 ≤ m → m ≤ 8 →
        ‖iteratedFDeriv ℝ m Lt x‖ ≤ CR * F.Bw s Zh (Icc F.α F.θ) i k) ∧
      ∀ x : Pos, ‖x‖ < 3 →
        |F.Lrow s (Function.update (shift Zh ξ₀) i ((Zh i).1 - R • x, (Zh i).2)) i k - Lt x|
          ≤ CR * R * F.Bw s Zh (Icc F.α F.θ) i k :=
    fun k hk => hrow F N s Bs T pad cf h hs Zh ξ₀ hξ₀ i k (hIk k hk).1
  choose! Lt hLs hL0 hLj hLe using hex
  set z : Fin N → Pos → ℝ := fun k x => P.χ (gz 2 N * Lt k x) with hz
  set C₀ := ∏ k ∈ I, P.χ (gz 2 N * F.Lrow s (shift Zh ξ₀) j k) with hC₀
  have hC₀01 : 0 ≤ C₀ ∧ C₀ ≤ 1 :=
    ⟨Finset.prod_nonneg fun k _ => (hP.χ.range _).1,
      Finset.prod_le_one₀ (fun k _ => (hP.χ.range _).1) fun k _ => (hP.χ.range _).2⟩
  have hzs : ∀ k ∈ I, ContDiff ℝ ∞ (z k) := fun k hk => hχs.comp (contDiff_const.mul (hLs k hk))
  have hz01 : ∀ k ∈ I, ∀ x, 0 ≤ z k x ∧ z k x ≤ 1 := fun k _ x => hP.χ.range _
  have hzj : ∀ x : Pos, ‖x‖ < 3 → ∀ k ∈ I, ∀ n, 1 ≤ n → n ≤ 8 →
      ‖iteratedFDeriv ℝ n (z k) x‖ ≤ Ka * Λ ^ 8 * (CR * d k) := by
    intro x hx k hk n hn hn8
    have hdk : d k ≤ 125000 * Λ :=
      (Finset.single_le_sum (fun k _ => hd0 k) hk).trans hdsum
    have hQ : CR * (gz 2 N * F.Bw s Zh (Icc F.α F.θ) i k) ≤ q * Λ := by
      refine (mul_le_mul_of_nonneg_left hdk hCR).trans ?_
      have h0 : CR * 125000 ≤ q := by rw [hq]; exact le_add_of_nonneg_right zero_le_one
      exact (le_of_eq (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_right h0 (zero_le_one.trans hΛ))
    have h1 := mkr_chi_jets P.χ hχs G hG (gz 2 N) CR _ (q * Λ) (Lt k) (hLs k hk) x hgz.le hCR (hBw0 k) hQ
      (fun m hm1 hm8 => hLj k hk x hx m hm1 hm8) n hn hn8
    have h2 : max 1 (q * Λ) = q * Λ := max_eq_right (one_le_mul_of_one_le_of_one_le hq1 hΛ)
    rw [h2] at h1
    exact h1.trans_eq (by simp only [hKa, hd]; ring)
  have hsumz : ∑ k ∈ I, Ka * Λ ^ 8 * (CR * d k) ≤ Ka * q * Λ ^ 9 := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : CR * ∑ k ∈ I, d k ≤ q * Λ := by
      refine (mul_le_mul_of_nonneg_left hdsum hCR).trans ?_
      have h0 : CR * 125000 ≤ q := by rw [hq]; exact le_add_of_nonneg_right zero_le_one
      exact (le_of_eq (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_right h0 (zero_le_one.trans hΛ))
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  have hZs : ContDiff ℝ ∞ (fun x => ∏ k ∈ I, z k x) := contDiff_prod fun k hk => hzs k hk
  have hZj : ∀ x : Pos, ‖x‖ < 3 → ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun x => ∏ k ∈ I, z k x) x‖ ≤ (K₂ * Λ ^ 9) ^ 8 := by
    intro x hx m hm8
    have h1 := (mkr_prod_jets I z (fun k => Ka * Λ ^ 8 * (CR * d k)) hzs hz01
      (fun k _ => mul_nonneg (by positivity) (mul_nonneg hCR (hd0 k))) x (hzj x hx)).2 m hm8
    have h2 : 1 + 256 * ∑ k ∈ I, Ka * Λ ^ 8 * (CR * d k) ≤ K₂ * Λ ^ 9 := by
      have h3 : (1:ℝ) ≤ Λ ^ 9 := one_le_pow₀ hΛ
      rw [hK₂]
      linarith only [hsumz, h3]
    have h4 : (0:ℝ) ≤ 1 + 256 * ∑ k ∈ I, Ka * Λ ^ 8 * (CR * d k) := by
      have : 0 ≤ ∑ k ∈ I, Ka * Λ ^ 8 * (CR * d k) :=
        Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (mul_nonneg hCR (hd0 k))
      linarith only [this]
    have h5 : (1:ℝ) ≤ K₂ * Λ ^ 9 := one_le_mul_of_one_le_of_one_le hK₂1 (one_le_pow₀ hΛ)
    exact h1.trans ((pow_le_pow_left₀ h4 h2 m).trans (pow_le_pow_right₀ h5 hm8))
  -- the markers
  set aff : Fin N → Fin N → (Fin N → Pos) → ℝ := fun a k ξ => signedIncrAffineMarker (F := F) s Zh ξ E a k with haff
  set Mk : Fin N → Pos → ℝ := fun k x => aff i k (Function.update ξ₀ i x) with hMk
  have hMall : ∀ k ∈ I, ContDiff ℝ ∞ (Mk k) ∧ (∀ x, 0 ≤ Mk k x ∧ Mk k x ≤ 1) ∧
      ∀ x : Pos, ‖x‖ < 3 → ∀ n ≤ 8, ‖iteratedFDeriv ℝ n (Mk k) x‖ ≤ Cm :=
    fun k hk => hmark F N s hFP hαθ Zh ξ₀ hξ₀ i k (hIk k hk).1 E hE
  haveI hdec : DecidablePred (fun k => (F.cgraph s Zh A).Adj i k) := Classical.decPred _
  set Tt := I.filter (fun k => (F.cgraph s Zh A).Adj i k) with hTt
  have hTsub : ∀ k ∈ Tt, k ∈ I := fun k hk => (Finset.mem_filter.mp hk).1
  have hTcard : (Tt.card : ℝ) ≤ Λ := by
    refine le_trans ?_ (hS.comp i hi)
    refine Nat.cast_le.mpr (Finset.card_le_card fun k hk => ?_)
    classical
    unfold Pred.ccomp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.reachable⟩
  set y : Fin N → Pos → ℝ := fun k x => 1 - Mk k x with hy'
  have hys : ∀ k ∈ Tt, ContDiff ℝ ∞ (y k) := fun k hk => contDiff_const.sub (hMall k (hTsub k hk)).1
  have hy01 : ∀ k ∈ Tt, ∀ x, 0 ≤ y k x ∧ y k x ≤ 1 := by
    intro k hk x
    have := (hMall k (hTsub k hk)).2.1 x
    exact ⟨by simp only [hy']; linarith only [this.2], by simp only [hy']; linarith only [this.1]⟩
  have hyj : ∀ x : Pos, ‖x‖ < 3 → ∀ k ∈ Tt, ∀ n, 1 ≤ n → n ≤ 8 → ‖iteratedFDeriv ℝ n (y k) x‖ ≤ Cm := by
    intro x hx k hk n hn hn8
    have he : y k = (fun _ => (1:ℝ)) - Mk k := rfl
    rw [he, iteratedFDeriv_sub_apply contDiff_const.contDiffAt
      (((hMall k (hTsub k hk)).1.of_le (le_inf n)).contDiffAt), iteratedFDeriv_const_of_ne (by omega),
      Pi.zero_apply, zero_sub, norm_neg]
    exact (hMall k (hTsub k hk)).2.2 x hx n hn8
  have hYs : ContDiff ℝ ∞ (fun x => ∏ k ∈ Tt, y k x) := contDiff_prod fun k hk => hys k hk
  have hYj : ∀ x : Pos, ‖x‖ < 3 → ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun x => ∏ k ∈ Tt, y k x) x‖ ≤ (K₃ * Λ) ^ 8 := by
    intro x hx m hm8
    have h1 := (mkr_prod_jets Tt y (fun _ => Cm) hys hy01 (fun _ _ => hCm) x (hyj x hx)).2 m hm8
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : 1 + 256 * ((Tt.card : ℝ) * Cm) ≤ K₃ * Λ := by
      have h3 := mul_le_mul_of_nonneg_right hTcard hCm
      rw [hK₃]
      linarith only [h3, hΛ]
    have h4 : (0:ℝ) ≤ 1 + 256 * ((Tt.card : ℝ) * Cm) := by positivity
    have h5 : (1:ℝ) ≤ K₃ * Λ := one_le_mul_of_one_le_of_one_le hK₃1 hΛ
    exact h1.trans ((pow_le_pow_left₀ h4 h2 m).trans (pow_le_pow_right₀ h5 hm8))
  set D₀ := ∏ k ∈ I, (1 - aff j k ξ₀) with hD₀
  have haff01 : ∀ k ∈ I, 0 ≤ 1 - aff j k ξ₀ ∧ 1 - aff j k ξ₀ ≤ 1 := by
    intro k hk
    have hjk := (hIk k hk).2
    have := (hmark F N s hFP hαθ Zh ξ₀ hξ₀ j k hjk E hE).2.1 (ξ₀ j)
    simp only [Function.update_eq_self] at this
    exact ⟨by simp only [haff]; linarith only [this.2], by simp only [haff]; linarith only [this.1]⟩
  have hD₀01 : 0 ≤ D₀ ∧ D₀ ≤ 1 :=
    ⟨Finset.prod_nonneg fun k hk => (haff01 k hk).1,
      Finset.prod_le_one₀ (fun k hk => (haff01 k hk).1) fun k hk => (haff01 k hk).2⟩
  set c : Pos → ℝ := fun x => C₀ * ∏ k ∈ I, z k x with hc
  set dt : Pos → ℝ := fun x => D₀ * ∏ k ∈ Tt, y k x with hdt
  have hcs : ContDiff ℝ ∞ c := contDiff_const.mul hZs
  have hds : ContDiff ℝ ∞ dt := contDiff_const.mul hYs
  have hc01 : ∀ x, 0 ≤ c x ∧ c x ≤ 1 := by
    intro x
    have h1 : 0 ≤ ∏ k ∈ I, z k x := Finset.prod_nonneg fun k hk => (hz01 k hk x).1
    have h2 : ∏ k ∈ I, z k x ≤ 1 :=
      Finset.prod_le_one₀ (fun k hk => (hz01 k hk x).1) fun k hk => (hz01 k hk x).2
    exact ⟨mul_nonneg hC₀01.1 h1, (mul_le_of_le_one_left h1 hC₀01.2).trans h2⟩
  have hd01 : ∀ x, 0 ≤ dt x ∧ dt x ≤ 1 := by
    intro x
    have h1 : 0 ≤ ∏ k ∈ Tt, y k x := Finset.prod_nonneg fun k hk => (hy01 k hk x).1
    have h2 : ∏ k ∈ Tt, y k x ≤ 1 :=
      Finset.prod_le_one₀ (fun k hk => (hy01 k hk x).1) fun k hk => (hy01 k hk x).2
    exact ⟨mul_nonneg hD₀01.1 h1, (mul_le_of_le_one_left h1 hD₀01.2).trans h2⟩
  have hcj : ∀ x : Pos, ‖x‖ < 3 → ∀ m ≤ 8, ‖iteratedFDeriv ℝ m c x‖ ≤ (K₂ * Λ ^ 9) ^ 8 := by
    intro x hx m hm8
    have he : iteratedFDeriv ℝ m c x = C₀ • iteratedFDeriv ℝ m (fun x => ∏ k ∈ I, z k x) x :=
      iteratedFDeriv_const_smul_apply' (a := C₀) (hZs.of_le (le_inf m)).contDiffAt
    rw [he, norm_smul, Real.norm_of_nonneg hC₀01.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hC₀01.2).trans (hZj x hx m hm8)
  have hdj : ∀ x : Pos, ‖x‖ < 3 → ∀ m ≤ 8, ‖iteratedFDeriv ℝ m dt x‖ ≤ (K₃ * Λ) ^ 8 := by
    intro x hx m hm8
    have he : iteratedFDeriv ℝ m dt x = D₀ • iteratedFDeriv ℝ m (fun x => ∏ k ∈ Tt, y k x) x :=
      iteratedFDeriv_const_smul_apply' (a := D₀) (hYs.of_le (le_inf m)).contDiffAt
    rw [he, norm_smul, Real.norm_of_nonneg hD₀01.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hD₀01.2).trans (hYj x hx m hm8)
  refine ⟨fun x => c x * dt x, hcs.mul hds, fun x => ⟨mul_nonneg (hc01 x).1 (hd01 x).1,
    (mul_le_of_le_one_left (hd01 x).1 (hc01 x).2).trans (hd01 x).2⟩, ?_, ?_⟩
  · intro x hx m hm8
    refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) hcs hds x (n := m) (le_inf m)).trans ?_
    have hterm : ∀ a ∈ Finset.range (m + 1), (m.choose a : ℝ) * ‖iteratedFDeriv ℝ a c x‖ *
        ‖iteratedFDeriv ℝ (m - a) dt x‖ ≤ (m.choose a : ℝ) * ((K₂ * Λ ^ 9) ^ 8 * (K₃ * Λ) ^ 8) := by
      intro a ha
      have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hcj x hx a (by omega)) (hdj x hx _ (by omega))
        (norm_nonneg _) (by positivity)) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hsum : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) = 2 ^ m := by exact_mod_cast Nat.sum_range_choose m
    rw [hsum]
    have h7 : (2:ℝ) ^ m ≤ 256 := (pow_le_pow_right₀ (by norm_num) hm8).trans_eq (by norm_num)
    refine (mul_le_mul_of_nonneg_right h7 (by positivity)).trans ?_
    have e1 : 256 * ((K₂ * Λ ^ 9) ^ 8 * (K₃ * Λ) ^ 8) = (256 * K₂ ^ 8 * K₃ ^ 8) * Λ ^ 80 := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right hK₁d (pow_nonneg (zero_le_one.trans hΛ) _)
  · intro x hx Z
    have hx3 : ‖x‖ < 3 := by linarith only [hx]
    set ξ := Function.update ξ₀ i x with hξd
    have hξ : ∀ l, ‖ξ l‖ ≤ 1 := by
      intro l
      by_cases hl : l = i
      · subst hl; rw [hξd, Function.update_self]; exact hx
      · rw [hξd, Function.update_of_ne hl]; exact hξ₀ l
    have hZ : Z = shift Zh ξ := by
      funext l
      by_cases hl : l = i
      · subst hl
        simp only [Z, Function.update_self, shift, hξd, ← hRd]
      · simp only [Z, Function.update_of_ne hl, shift, hξd]
    -- multiplier
    have hmult : F.mult s Z i j = C₀ * ∏ k ∈ I, P.χ (gz 2 N * F.Lrow s Z i k) := by
      unfold Pred.mult
      rw [Finset.prod_mul_distrib, hFP, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      have hZj : Z j = shift Zh ξ₀ j := Function.update_of_ne hij.symm _ _
      have hZk : Z k = shift Zh ξ₀ k := Function.update_of_ne (hIk k hk).1.symm _ _
      unfold Pred.Lrow Pred.rel Pred.path
      rw [hZj, hZk]
    have hec : |F.mult s Z i j - c x| ≤ E₁ * Λ * R := by
      rw [hmult, hc]
      simp only []
      rw [← mul_sub, abs_mul, abs_of_nonneg hC₀01.1]
      refine (mul_le_of_le_one_left (abs_nonneg _) hC₀01.2).trans ?_
      refine (mkr_prod_diff I (fun k => P.χ (gz 2 N * F.Lrow s Z i k)) (fun k => z k x)
        (fun k _ => hP.χ.range _) (fun k hk => hz01 k hk x)).trans ?_
      have h1 : ∀ k ∈ I, |P.χ (gz 2 N * F.Lrow s Z i k) - z k x| ≤ G * CR * R * d k := by
        intro k hk
        refine (hχlip _ _).trans ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg hgz.le]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hLe k hk x hx3) hgz.le) hG0).trans_eq ?_
        simp only [hd]; ring
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left hdsum (by positivity)).trans_eq ?_
      rw [hE₁]; ring
    -- marker
    have hed : |F.mark s Z E i j - dt x| ≤ E₂ * Λ * H ^ 2 := by
      have h1 := signed_incr_marker_product_error s Zh ξ hξ P Bs T pad Cf cf h hFPok hR hs.hexp E hE H hH
        hwin L (hFP.symm ▸ hL) A Λ (by linarith only [hA]) S hS i j hi hj
      have h2 : (∏ k ∈ (Finset.univ.erase i).erase j,
          (1 - signedIncrAffineMarker (F := F) s Zh ξ E i k) *
          (1 - signedIncrAffineMarker (F := F) s Zh ξ E j k)) = dt x := by
        rw [← hI, Finset.prod_mul_distrib, hdt, mul_comm]
        congr 1
        · rw [hD₀]
          refine Finset.prod_congr rfl fun k hk => ?_
          have hjk := (hIk k hk).2
          simp only [haff, signedIncrAffineMarker, hξd, Function.update_of_ne hij.symm,
            Function.update_of_ne (hIk k hk).1.symm]
        · rw [hTt]
          symm
          refine Finset.prod_filter_of_ne (p := fun k => (F.cgraph s Zh A).Adj i k) fun k hk hne => ?_
          by_contra hna
          apply hne
          have h3 : Mk k x = 0 := by
            have hik := (hIk k hk).1
            refine signed_incr_marker_nonadj s Zh P Bs T pad Cf cf h hFPok R A hRd hR (by linarith only [hA])
              i k hik hna E _ fun t _ => ?_
            rw [hξd.symm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hRd ▸ hR.le), ← hRd]
            have h4 : ‖ξ k - ξ i‖ ≤ 4 := by
              refine (norm_sub_le _ _).trans ?_
              linarith only [hξ k, hξ i]
            exact (mul_le_mul_of_nonneg_left h4 hR.le).trans_eq (mul_comm _ _)
          show 1 - Mk k x = 1
          rw [h3, sub_zero]
      rw [h2, ← hZ] at h1
      refine h1.trans_eq ?_
      rw [hE₂]; ring
    have hmm := mkr_mult_mem_aux (F := F) s Z hFPok i j
    have hsplit : F.mult s Z i j * F.mark s Z E i j - c x * dt x =
        (F.mult s Z i j - c x) * F.mark s Z E i j + c x * (F.mark s Z E i j - dt x) := by ring
    have hmk := mkr_mark_mem_aux (F := F) s Z hFPok E hE i j
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hmk.1, abs_of_nonneg (hc01 x).1]
    refine (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hmk.2).trans hec)
      ((mul_le_of_le_one_left (abs_nonneg _) (hc01 x).2).trans hed)).trans ?_
    have h1 : Λ ≤ Λ ^ 2 := le_self_pow₀ hΛ (by norm_num)
    have h2 : E₁ * Λ * R ≤ K₁ * Λ ^ 2 * R := by
      refine mul_le_mul_of_nonneg_right ?_ hR.le
      exact mul_le_mul hK₁b h1 (zero_le_one.trans hΛ) (zero_le_one.trans hK₁a)
    have h3 : E₂ * Λ * H ^ 2 ≤ K₁ * Λ ^ 2 * H ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact mul_le_mul hK₁c h1 (zero_le_one.trans hΛ) (zero_le_one.trans hK₁a)
    exact (add_le_add h2 h3).trans_eq (by ring)

end ChaosF.S7
