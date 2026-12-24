module

public import ChaosF.Section3.Proofs.MkSmallA
public import ChaosF.Section3.Proofs.EncCountB
public import ChaosF.Section3.Proofs.SparseMeas

/-! # Part F, Section 3: the sum of the bump derivatives over the centres (FILE MkSmallB, prefix `mks_`)

For a time `u` the functional `mks_g H V 𝒞 τ u z a = ∑_{c ∈ 𝒞, u < τ c} ec_G (2V) c z u a` is the sum over the centres still
active at `u`.  Pointwise in `u`: the acceleration `mks_acc` splits into the pair forces and the exterior force; the pair forces
are antisymmetric (`ec_pair_sym`), and a pair with an endpoint within `20 V` of an active centre has pair level at most `13 V`,
so its contribution is at most a constant times the integrand of `sparseSum` (`mks_min_cmp`).  The exterior force contributes
at most `(L/V)·M·|f|` by the lattice count `mks_count`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 Set Filter Topology MeasureTheory Classical

variable {N : ℕ}

/-- The sum of the bump derivatives over the centres active at `u`. -/
noncomputable def mks_g (H V : ℝ) (𝒞 : Finset Phase) (τ : Phase → ℝ) (u : ℝ) (z : Phase) (a : Pos) : ℝ :=
  ∑ c ∈ 𝒞, if u < τ c then ec_G H (2 * V) c z u a else 0

lemma mks_g_add (H V : ℝ) (𝒞 : Finset Phase) (τ : Phase → ℝ) (u : ℝ) (z : Phase) (a b : Pos) :
    mks_g H V 𝒞 τ u z (a + b) = mks_g H V 𝒞 τ u z a + mks_g H V 𝒞 τ u z b := by
  unfold mks_g
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  split_ifs
  · exact ec_G_add _ _ _ _ _ _ _
  · simp

lemma mks_g_sum (H V : ℝ) (𝒞 : Finset Phase) (τ : Phase → ℝ) (u : ℝ) (z : Phase) {ι : Type*} (s : Finset ι)
    (x : ι → Pos) : mks_g H V 𝒞 τ u z (∑ l ∈ s, x l) = ∑ l ∈ s, mks_g H V 𝒞 τ u z (x l) := by
  unfold mks_g
  simp only [ec_G_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  split_ifs <;> simp

lemma mks_g_neg (H V : ℝ) (𝒞 : Finset Phase) (τ : Phase → ℝ) (u : ℝ) (z : Phase) (a : Pos) :
    mks_g H V 𝒞 τ u z (-a) = -mks_g H V 𝒞 τ u z a := by
  unfold mks_g
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  split_ifs
  · exact ec_G_neg _ _ _ _ _ _
  · simp

/-- The comparison of the truncated size with the pair level: `min(r,V)/V² ≤ 169 min(r,K)/K²` for `K ≤ 13 V`. -/
lemma mks_min_cmp {r K V : ℝ} (hr : 0 ≤ r) (hK : 0 < K) (hV : 0 < V) (hKV : K ≤ 13 * V) :
    min r V / V ^ 2 ≤ 169 * (min r K / K ^ 2) := by
  rcases le_total r K with h | h
  · rw [min_eq_left h]
    have h1 : min r V ≤ r := min_le_left _ _
    have h2 : K ^ 2 ≤ 169 * V ^ 2 := by nlinarith
    have h3 : r / V ^ 2 ≤ 169 * (r / K ^ 2) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hr (sub_nonneg.2 h2)]
    exact (div_le_div_of_nonneg_right h1 (by positivity)).trans h3
  · rw [min_eq_right h]
    have h1 : min r V ≤ V := min_le_right _ _
    calc min r V / V ^ 2 ≤ V / V ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
      _ = 1 / V := by field_simp
      _ ≤ 169 * (K / K ^ 2) := by
        rw [show 169 * (K / K ^ 2) = 169 / K by field_simp]
        rw [div_le_div_iff₀ hV hK]
        linarith

/-- The minimum of a difference with a scale: `min(d,2V) ≤ 3 min(r,V)` for `d ≤ 3r`. -/
lemma mks_min_scale {d r V : ℝ} (hd : d ≤ 3 * r) (hV : 0 < V) (hr : 0 ≤ r) :
    min d (2 * V) ≤ 3 * min r V := by
  rcases le_total r V with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans hd
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by linarith)

/-- The constant of the gradient difference: `2 (L2+2L) min(d,2V)/(2V)² ≤ (3/2)(L2+2L) min(r,V)/V²`. -/
lemma mks_kappa {L L2 V d r k : ℝ} (hL0 : 0 ≤ L) (hL2 : 0 ≤ L2) (hV : 0 < V) (hk : 0 ≤ k) (hd : d ≤ 3 * r)
    (hr : 0 ≤ r) :
    2 * (L2 + 2 * L) * min d (2 * V) / (2 * V) ^ 2 * k ≤ 3 / 2 * (L2 + 2 * L) * k * (min r V / V ^ 2) := by
  have hs := mks_min_scale hd hV hr
  have hA : min d (2 * V) / (2 * V) ^ 2 ≤ 3 / 4 * (min r V / V ^ 2) := by
    have := div_le_div_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ (2 * V) ^ 2)
    calc min d (2 * V) / (2 * V) ^ 2 ≤ 3 * min r V / (2 * V) ^ 2 := this
      _ = 3 / 4 * (min r V / V ^ 2) := by field_simp; ring
  have hc : 0 ≤ 2 * (L2 + 2 * L) := by positivity
  calc 2 * (L2 + 2 * L) * min d (2 * V) / (2 * V) ^ 2 * k
      = (2 * (L2 + 2 * L)) * (min d (2 * V) / (2 * V) ^ 2) * k := by ring
    _ ≤ (2 * (L2 + 2 * L)) * (3 / 4 * (min r V / V ^ 2)) * k := by
        apply mul_le_mul_of_nonneg_right _ hk
        exact mul_le_mul_of_nonneg_left hA hc
    _ = 3 / 2 * (L2 + 2 * L) * k * (min r V / V ^ 2) := by ring

/-- The exterior part: at most `(L/V) |a| M` for the centres active at `u`, by the lattice count. -/
lemma mks_g_bound_ext {L H V u : ℝ} (𝒞 : Finset Phase) (τ : Phase → ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ L) (hH : 0 < H) (hV : 0 < V) (hu0 : 0 ≤ u) (hu : u ≤ 2 * H)
    (hlat : ∀ c ∈ 𝒞, ∃ a b : Fin 3 → ℤ, (∀ i, c.1 i = V * a i) ∧ ∀ i, c.2 i = V * b i) (z : Phase) (a : Pos) :
    ‖mks_g H V 𝒞 τ u z a‖ ≤ L / V * ‖a‖ * 43 ^ 6 := by
  unfold mks_g
  have hc : ∀ c ∈ 𝒞, ‖(if u < τ c then ec_G H (2 * V) c z u a else 0)‖ ≤
      L / V * ‖a‖ * (if ‖z - c‖ ≤ 20 * V then (1 : ℝ) else 0) := by
    intro c _
    by_cases hu' : u < τ c
    · by_cases hn : ‖z - c‖ ≤ 20 * V
      · rw [if_pos hu', if_pos hn, mul_one]
        exact mks_G_bound hL0 hL hH hV hu0 hu c z a
      · have h0 := ec_G_zero (Hs := H) (Wr := 2 * V) (u := u) c z a (by linarith) (by linarith [not_le.1 hn])
        rw [if_pos hu', if_neg hn, h0]
        simp
    · rw [if_neg hu']
      simp only [norm_zero]
      have : (0 : ℝ) ≤ L / V * ‖a‖ * (if ‖z - c‖ ≤ 20 * V then (1 : ℝ) else 0) := by
        apply mul_nonneg (by positivity)
        split_ifs <;> norm_num
      exact this
  have hsum : ∑ c ∈ 𝒞, (if ‖z - c‖ ≤ 20 * V then (1 : ℝ) else 0) ≤ 43 ^ 6 := by
    rw [Finset.sum_boole]
    exact_mod_cast mks_count hV 𝒞 hlat z
  calc ‖∑ c ∈ 𝒞, (if u < τ c then ec_G H (2 * V) c z u a else 0)‖
      ≤ ∑ c ∈ 𝒞, ‖(if u < τ c then ec_G H (2 * V) c z u a else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ c ∈ 𝒞, L / V * ‖a‖ * (if ‖z - c‖ ≤ 20 * V then (1 : ℝ) else 0) := Finset.sum_le_sum hc
    _ = L / V * ‖a‖ * ∑ c ∈ 𝒞, (if ‖z - c‖ ≤ 20 * V then (1 : ℝ) else 0) := by rw [Finset.mul_sum]
    _ ≤ L / V * ‖a‖ * 43 ^ 6 :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (by positivity) (norm_nonneg _))

/-- The norm of the pair force `charge • coreForce` is the pair size `pairF`. -/
lemma mks_norm_k (ζ : ℝ → ℝ) (ε : ℝ) (γ : ℝ → Config N) (u : ℝ) (i l : Fin N) :
    ‖charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1)‖ = Sparse.pairF ζ ε (γ u) i l := by
  unfold Sparse.pairF
  rw [norm_smul, Real.norm_of_nonneg (ec_charge_nonneg N)]

/-- **Pair bound**: the difference of the two sums over the centres for the pair force `k` between the marks `z`, `z'`. -/
lemma mks_pair_bd {L L2 V u R K rel : ℝ} (H : ℝ) (𝒞 : Finset Phase) (τ : Phase → ℝ) (lev : Phase → ℝ)
    (z z' : Phase) (k : Pos) (hL0 : 0 ≤ L) (hL2 : 0 ≤ L2) (hL : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ L)
    (hL2' : ∀ x y, ‖fderiv ℝ ec_theta x - fderiv ℝ ec_theta y‖ ≤ L2 * ‖x - y‖) (hH : 0 < H) (hV : 0 < V)
    (hu0 : 0 ≤ u) (huH : u ≤ 2 * H)
    (hlat : ∀ c ∈ 𝒞, ∃ a b : Fin 3 → ℤ, (∀ i, c.1 i = V * a i) ∧ ∀ i, c.2 i = V * b i)
    (hlev : ∀ c ∈ 𝒞, u < τ c → lev c ≤ 12 * V) (hlip : ∀ w w' : Phase, |lev w - lev w'| ≤ ‖w - w'‖ / 1000)
    (hR : 13 * V ≤ R) (hrel : 0 ≤ rel) (hd : ‖z - z'‖ ≤ 3 * rel) (hKpos : 0 < K) (hKz : K ≤ lev z)
    (hKz' : K ≤ lev z') :
    mks_g H V 𝒞 τ u z k - mks_g H V 𝒞 τ u z' k ≤
      if K ≤ R then 507 * 43 ^ 6 * (L2 + 2 * L) * (‖k‖ * (min rel K / K ^ 2)) else 0 := by
  have hQ : 0 ≤ (if K ≤ R then 507 * 43 ^ 6 * (L2 + 2 * L) * (‖k‖ * (min rel K / K ^ 2)) else 0) := by
    split_ifs
    · apply mul_nonneg (mul_nonneg (by norm_num) (by linarith))
      exact mul_nonneg (norm_nonneg _) (div_nonneg (le_min hrel hKpos.le) (by positivity))
    · exact le_rfl
  -- a centre near one endpoint, active at `u`, forces `K ≤ 13 V`
  have hnear : ∀ w w' : Phase, ∀ c ∈ 𝒞, u < τ c → ‖w - c‖ ≤ 20 * V → K ≤ lev w → K ≤ 13 * V := by
    intro w w' c hc hu' hn hKw
    have h1 := (le_abs_self _).trans (hlip w c)
    have h2 := hlev c hc hu'
    linarith
  by_cases hK13 : K ≤ 13 * V
  · have hKR : K ≤ R := hK13.trans hR
    rw [if_pos hKR]
    set κ : ℝ := 2 * (L2 + 2 * L) * min ‖z - z'‖ (2 * V) / (2 * V) ^ 2 * ‖k‖ with hκ
    have hκ0 : 0 ≤ κ := by
      rw [hκ]
      apply mul_nonneg (div_nonneg (mul_nonneg (by linarith) (le_min (norm_nonneg _) (by linarith))) (by positivity))
      exact norm_nonneg _
    have hper : ∀ c ∈ 𝒞, |(if u < τ c then ec_G H (2 * V) c z u k else 0) -
        (if u < τ c then ec_G H (2 * V) c z' u k else 0)| ≤
        κ * ((if ‖z - c‖ ≤ 20 * V then (1 : ℝ) else 0) + (if ‖z' - c‖ ≤ 20 * V then (1 : ℝ) else 0)) := by
      intro c hc
      by_cases hu' : u < τ c
      · by_cases hn : ‖z - c‖ ≤ 20 * V ∨ ‖z' - c‖ ≤ 20 * V
        · have hone : (1 : ℝ) ≤ (if ‖z - c‖ ≤ 20 * V then (1 : ℝ) else 0) +
              (if ‖z' - c‖ ≤ 20 * V then (1 : ℝ) else 0) := by
            rcases hn with h | h
            · simp only [if_pos h]; split_ifs <;> norm_num
            · simp only [if_pos h]; split_ifs <;> norm_num
          rw [if_pos hu', if_pos hu']
          have hlip' := mks_G_lip hL0 hL2 hL hL2' hH hV hu0 huH c z z' k
          calc _ ≤ κ := hlip'
            _ ≤ κ * _ := le_mul_of_one_le_right hκ0 hone
        · push_neg at hn
          rw [if_pos hu', if_pos hu', ec_G_zero (Hs := H) (Wr := 2 * V) (u := u) c z k (by linarith)
            (by linarith [hn.1]), ec_G_zero (Hs := H) (Wr := 2 * V) (u := u) c z' k (by linarith)
            (by linarith [hn.2])]
          simp only [sub_self, abs_zero]
          rw [if_neg (not_le.2 hn.1), if_neg (not_le.2 hn.2)]
          simp [hκ0]
      · simp only [if_neg hu', sub_self, abs_zero]
        apply mul_nonneg hκ0
        split_ifs <;> norm_num
    have hsum : |mks_g H V 𝒞 τ u z k - mks_g H V 𝒞 τ u z' k| ≤
        κ * (∑ c ∈ 𝒞, (if ‖z - c‖ ≤ 20 * V then (1 : ℝ) else 0) +
          ∑ c ∈ 𝒞, (if ‖z' - c‖ ≤ 20 * V then (1 : ℝ) else 0)) := by
      unfold mks_g
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ c ∈ 𝒞, |(if u < τ c then ec_G H (2 * V) c z u k else 0) -
            (if u < τ c then ec_G H (2 * V) c z' u k else 0)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c ∈ 𝒞, κ * ((if ‖z - c‖ ≤ 20 * V then (1 : ℝ) else 0) +
            (if ‖z' - c‖ ≤ 20 * V then (1 : ℝ) else 0)) := Finset.sum_le_sum hper
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hc1 : ∑ c ∈ 𝒞, (if ‖z - c‖ ≤ 20 * V then (1 : ℝ) else 0) ≤ 43 ^ 6 := by
      rw [Finset.sum_boole]; exact_mod_cast mks_count hV 𝒞 hlat z
    have hc2 : ∑ c ∈ 𝒞, (if ‖z' - c‖ ≤ 20 * V then (1 : ℝ) else 0) ≤ 43 ^ 6 := by
      rw [Finset.sum_boole]; exact_mod_cast mks_count hV 𝒞 hlat z'
    have hκ1 : κ ≤ 3 / 2 * (L2 + 2 * L) * ‖k‖ * (min rel V / V ^ 2) :=
      mks_kappa hL0 hL2 hV (norm_nonneg k) hd hrel
    have hκ2 : min rel V / V ^ 2 ≤ 169 * (min rel K / K ^ 2) := mks_min_cmp hrel hKpos hV hK13
    have hpos3 : 0 ≤ 3 / 2 * (L2 + 2 * L) * ‖k‖ := mul_nonneg (mul_nonneg (by norm_num) (by linarith))
      (norm_nonneg _)
    have hκ3 : κ ≤ 3 / 2 * (L2 + 2 * L) * ‖k‖ * (169 * (min rel K / K ^ 2)) :=
      hκ1.trans (mul_le_mul_of_nonneg_left hκ2 hpos3)
    calc mks_g H V 𝒞 τ u z k - mks_g H V 𝒞 τ u z' k ≤ |mks_g H V 𝒞 τ u z k - mks_g H V 𝒞 τ u z' k| :=
          le_abs_self _
      _ ≤ κ * (∑ c ∈ 𝒞, (if ‖z - c‖ ≤ 20 * V then (1 : ℝ) else 0) +
          ∑ c ∈ 𝒞, (if ‖z' - c‖ ≤ 20 * V then (1 : ℝ) else 0)) := hsum
      _ ≤ κ * (43 ^ 6 + 43 ^ 6) := mul_le_mul_of_nonneg_left (add_le_add hc1 hc2) hκ0
      _ ≤ (3 / 2 * (L2 + 2 * L) * ‖k‖ * (169 * (min rel K / K ^ 2))) * (43 ^ 6 + 43 ^ 6) :=
          mul_le_mul_of_nonneg_right hκ3 (by positivity)
      _ = 507 * 43 ^ 6 * (L2 + 2 * L) * (‖k‖ * (min rel K / K ^ 2)) := by ring
  · have hzero : ∀ c ∈ 𝒞, (if u < τ c then ec_G H (2 * V) c z u k else 0) -
        (if u < τ c then ec_G H (2 * V) c z' u k else 0) = 0 := by
      intro c hc
      by_cases hu' : u < τ c
      · by_cases hn : ‖z - c‖ ≤ 20 * V
        · exact absurd (hnear z z' c hc hu' hn hKz) hK13
        · by_cases hn' : ‖z' - c‖ ≤ 20 * V
          · exact absurd (hnear z' z c hc hu' hn' hKz') hK13
          · rw [if_pos hu', if_pos hu', ec_G_zero (Hs := H) (Wr := 2 * V) (u := u) c z k (by linarith)
              (by linarith [not_le.1 hn]), ec_G_zero (Hs := H) (Wr := 2 * V) (u := u) c z' k (by linarith)
              (by linarith [not_le.1 hn'])]
            simp
      · simp [hu']
    have hdiff0 : mks_g H V 𝒞 τ u z k - mks_g H V 𝒞 τ u z' k = 0 := by
      unfold mks_g
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero hzero
    rw [hdiff0]
    exact hQ

/-- **Pointwise bound** of the sum over the active centres of the bump derivatives at the time `u`. -/
lemma mks_pointwise {L L2 V u R : ℝ} (ζ : ℝ → ℝ) (ε : ℝ) (P : Sparse.Params) {A : Finset (Fin N)}
    (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) (𝒞 : Finset Phase) (τ : Phase → ℝ)
    (hL0 : 0 ≤ L) (hL2 : 0 ≤ L2) (hL : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ L)
    (hL2' : ∀ x y, ‖fderiv ℝ ec_theta x - fderiv ℝ ec_theta y‖ ≤ L2 * ‖x - y‖) (hH : 0 < P.H) (hV : 0 < V)
    (hu0 : 0 ≤ u) (huH : u ≤ 2 * P.H)
    (hlat : ∀ c ∈ 𝒞, ∃ a b : Fin 3 → ℤ, (∀ i, c.1 i = V * a i) ∧ ∀ i, c.2 i = V * b i)
    (hlev : ∀ c ∈ 𝒞, u < τ c → Sparse.level P A entry γ u c ≤ 12 * V)
    (hlip : ∀ w w' : Phase, |Sparse.level P A entry γ u w - Sparse.level P A entry γ u w'| ≤ ‖w - w'‖ / 1000)
    (hpos : ∀ w : Phase, 0 < Sparse.level P A entry γ u w) (hR : 13 * V ≤ R) :
    ∑ c ∈ 𝒞, (if u < τ c then ∑ i ∈ A, ec_G P.H (2 * V) c (Sparse.mark P.H 0 u (γ u i)) u
        (mks_acc ζ ε A f γ i u) else 0) ≤
      L / V * (∑ i ∈ A, ‖f u i‖) * 43 ^ 6 + 507 * 43 ^ 6 * (L2 + 2 * L) *
        ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ Sparse.pairLevel P A entry γ u i j ≤ R),
          Sparse.pairF ζ ε (γ u) i j * min (Sparse.relSize P.H (γ u i) (γ u j))
            (Sparse.pairLevel P A entry γ u i j) / Sparse.pairLevel P A entry γ u i j ^ 2 := by
  have hA : ∑ c ∈ 𝒞, (if u < τ c then ∑ i ∈ A, ec_G P.H (2 * V) c (Sparse.mark P.H 0 u (γ u i)) u
      (mks_acc ζ ε A f γ i u) else 0) =
      ∑ i ∈ A, mks_g P.H V 𝒞 τ u (Sparse.mark P.H 0 u (γ u i)) (mks_acc ζ ε A f γ i u) := by
    unfold mks_g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases h : u < τ c <;> simp [h]
  have hB : ∀ i ∈ A, mks_g P.H V 𝒞 τ u (Sparse.mark P.H 0 u (γ u i)) (mks_acc ζ ε A f γ i u) =
      ∑ l ∈ A.erase i, mks_g P.H V 𝒞 τ u (Sparse.mark P.H 0 u (γ u i))
        (charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1)) +
      mks_g P.H V 𝒞 τ u (Sparse.mark P.H 0 u (γ u i)) (f u i) := by
    intro i _
    unfold mks_acc
    rw [Finset.smul_sum, mks_g_add, mks_g_sum]
  rw [hA, Finset.sum_congr rfl hB, Finset.sum_add_distrib]
  have hsym : ∑ i ∈ A, ∑ l ∈ A.erase i, mks_g P.H V 𝒞 τ u (Sparse.mark P.H 0 u (γ u i))
      (charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1)) =
      ∑ i ∈ A, ∑ l ∈ A.filter (fun l => i < l),
        (mks_g P.H V 𝒞 τ u (Sparse.mark P.H 0 u (γ u i)) (charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1)) -
          mks_g P.H V 𝒞 τ u (Sparse.mark P.H 0 u (γ u l)) (charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1))) := by
    refine ec_pair_sym A (fun i a => mks_g P.H V 𝒞 τ u (Sparse.mark P.H 0 u (γ u i)) a)
      (fun i l => charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1)) (fun l a => mks_g_neg _ _ _ _ _ _ _) (fun i l => ?_)
    rw [← neg_sub (γ u i).1 (γ u l).1, coreForce_neg, smul_neg]
  rw [hsym]
  have hpair : ∀ i ∈ A, ∑ l ∈ A.filter (fun l => i < l),
      (mks_g P.H V 𝒞 τ u (Sparse.mark P.H 0 u (γ u i)) (charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1)) -
        mks_g P.H V 𝒞 τ u (Sparse.mark P.H 0 u (γ u l)) (charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1))) ≤
      ∑ l ∈ A.filter (fun l => i < l), (if Sparse.pairLevel P A entry γ u i l ≤ R then
        507 * 43 ^ 6 * (L2 + 2 * L) * (‖charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1)‖ *
          (min (Sparse.relSize P.H (γ u i) (γ u l)) (Sparse.pairLevel P A entry γ u i l) /
            Sparse.pairLevel P A entry γ u i l ^ 2)) else 0) := by
    intro i _
    apply Finset.sum_le_sum
    intro l hl
    rw [Finset.mem_filter] at hl
    exact mks_pair_bd P.H 𝒞 τ (Sparse.level P A entry γ u) _ _ _ hL0 hL2 hL hL2' hH hV hu0 huH hlat hlev hlip hR
      (sm_relSize_nonneg hH _ _) (ec_mark_diff_le P.H u hH hu0 huH _ _) (lt_min (hpos _) (hpos _))
      (min_le_left _ _) (min_le_right _ _)
  have hext : ∀ i ∈ A, mks_g P.H V 𝒞 τ u (Sparse.mark P.H 0 u (γ u i)) (f u i) ≤ L / V * ‖f u i‖ * 43 ^ 6 := by
    intro i _
    have h := mks_g_bound_ext 𝒞 τ hL0 hL hH hV hu0 huH hlat (Sparse.mark P.H 0 u (γ u i)) (f u i)
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  refine (add_le_add (Finset.sum_le_sum fun i hi => hpair i hi) (Finset.sum_le_sum fun i hi => hext i hi)).trans
    (le_of_eq ?_)
  have hc1 : ∀ i ∈ A, ∑ l ∈ A.filter (fun l => i < l), (if Sparse.pairLevel P A entry γ u i l ≤ R then
        507 * 43 ^ 6 * (L2 + 2 * L) * (‖charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1)‖ *
          (min (Sparse.relSize P.H (γ u i) (γ u l)) (Sparse.pairLevel P A entry γ u i l) /
            Sparse.pairLevel P A entry γ u i l ^ 2)) else 0) =
      507 * 43 ^ 6 * (L2 + 2 * L) * ∑ j ∈ A.filter (fun j => i < j ∧ Sparse.pairLevel P A entry γ u i j ≤ R),
        Sparse.pairF ζ ε (γ u) i j * min (Sparse.relSize P.H (γ u i) (γ u j))
          (Sparse.pairLevel P A entry γ u i j) / Sparse.pairLevel P A entry γ u i j ^ 2 := by
    intro i _
    rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    by_cases h1 : i < l <;> by_cases h2 : Sparse.pairLevel P A entry γ u i l ≤ R <;>
      simp [h1, h2, mks_norm_k, mul_div_assoc]
  have hc2 : ∑ i ∈ A, L / V * ‖f u i‖ * 43 ^ 6 = L / V * (∑ i ∈ A, ‖f u i‖) * 43 ^ 6 := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl hc1, hc2, ← Finset.mul_sum]
  ring

end ChaosF.Proofs
