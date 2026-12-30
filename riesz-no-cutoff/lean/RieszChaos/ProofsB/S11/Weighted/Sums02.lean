module

public import RieszChaos.ProofsB.S11.Weighted.Dyadic
public import RieszChaos.ProofsB.S11.Weighted.Spatial

public import RieszChaos.ProofsB.S11.Weighted.Sums01

/-!
# S11 auxiliary dyadic sum bounds

Cutoff and tail versions of the dyadic sums, used in the force-weighted
estimate: the sharp `a^{-β} M^3` bound when the dyadic scale is below `a`,
the `β = 3` logarithmic cutoff bound, and the finite prefix bound for
negative exponents.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7
lemma dyadic_rpow_tail_le {a L u s β : ℝ} (ha : 0 < a) (hL : 0 < L) (hu : 0 < u)
    (hs : 0 < s) (hsβ : s < β) :
    (∑' n : ℕ, if u < L * (1 / 2 : ℝ) ^ n then
        (a + L * (1 / 2 : ℝ) ^ n) ^ (-β) * (L * (1 / 2 : ℝ) ^ n) ^ s else 0) ≤
      ((1 - (2 : ℝ) ^ (s - β))⁻¹ + (1 - (1 / 2 : ℝ) ^ s)⁻¹) *
        (max a u) ^ (s - β) := by
  set q : ℝ := 1 / 2 with hq
  have hq0 : (0 : ℝ) ≤ q := by rw [hq]; norm_num
  have hq1 : q < 1 := by rw [hq]; norm_num
  set τ : ℝ := s - β with hτdef
  have hτ : τ < 0 := by rw [hτdef]; linarith
  have hβ : 0 < β := by linarith
  have hex : ∃ n : ℕ, L * q ^ n ≤ u := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hu hL) (by norm_num : q < 1)
    refine ⟨n, ?_⟩
    have hlt : L * q ^ n < L * (u / L) := mul_lt_mul_of_pos_left hn hL
    have hlt' : L * q ^ n < u := by rwa [mul_div_cancel₀ _ hL.ne'] at hlt
    exact le_of_lt hlt'
  set K : ℕ := Nat.find hex with hKdef
  have hKspec : L * q ^ K ≤ u := Nat.find_spec hex
  have hKmin : ∀ m < K, u < L * q ^ m := fun m hm => not_le.mp (Nat.find_min hex hm)
  set g : ℕ → ℝ := fun n => if u < L * q ^ n then
    (a + L * q ^ n) ^ (-β) * (L * q ^ n) ^ s else 0 with hg
  have hzero : ∀ n ∉ Finset.range K, g n = 0 := by
    intro n hn
    have hge : K ≤ n := by
      by_contra h
      have hnlt : n < K := by omega
      exact hn (Finset.mem_range.mpr hnlt)
    have hqle : q ^ n ≤ q ^ K := pow_le_pow_of_le_one hq0 hq1.le hge
    have hle : L * q ^ n ≤ L * q ^ K := mul_le_mul_of_nonneg_left hqle hL.le
    have hnot : ¬ u < L * q ^ n := not_lt.mpr (le_trans hle hKspec)
    simp [g, hnot]
  have htsum_eq : (∑' n : ℕ, g n) = ∑ n ∈ Finset.range K, g n :=
    tsum_eq_sum hzero
  rw [htsum_eq]
  have hfinset_eq : (∑ n ∈ Finset.range K, g n) =
      ∑ n ∈ Finset.range K, (a + L * q ^ n) ^ (-β) * (L * q ^ n) ^ s := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnlt : n < K := Finset.mem_range.mp hn
    have hcond : u < L * q ^ n := hKmin n hnlt
    simp [g, hcond]
  rw [hfinset_eq]
  by_cases hau : a ≤ u
  · -- all terms have `r_n ≥ u ≥ a`
    have hpre : ∀ n ∈ Finset.range K,
        (a + L * q ^ n) ^ (-β) * (L * q ^ n) ^ s ≤ (L * q ^ n) ^ τ := by
      intro n hn
      have hnlt : n < K := Finset.mem_range.mp hn
      have hr : u < L * q ^ n := hKmin n hnlt
      have hbase : L * q ^ n ≤ a + L * q ^ n := by
        have : 0 ≤ a := ha.le; linarith
      have hpow : (a + L * q ^ n) ^ (-β) ≤ (L * q ^ n) ^ (-β) := by
        have hrpos : 0 < L * q ^ n := lt_trans hu hr
        exact Real.rpow_le_rpow_of_nonpos hrpos hbase (by linarith)
      have hmul := mul_le_mul_of_nonneg_right hpow
        (Real.rpow_nonneg (mul_nonneg hL.le (pow_nonneg hq0 n)) s)
      have hcomb : (L * q ^ n) ^ (-β) * (L * q ^ n) ^ s = (L * q ^ n) ^ τ := by
        rw [← Real.rpow_add (lt_trans hu hr) (-β) s]
        congr 1
        rw [hτdef]; ring
      rw [hcomb] at hmul
      exact hmul
    have hbound := Finset.sum_le_sum hpre
    have hKcond : ∀ m < K, u ≤ L * q ^ m := fun m hm => (hKmin m hm).le
    have hle := dyadic_pow_prefix_finset_le hL hu hτ hKcond
    have hmax : max a u = u := max_eq_right hau
    calc (∑ n ∈ Finset.range K, (a + L * q ^ n) ^ (-β) * (L * q ^ n) ^ s)
        ≤ ∑ n ∈ Finset.range K, (L * q ^ n) ^ τ := hbound
      _ ≤ (1 - (2 : ℝ) ^ τ)⁻¹ * u ^ τ := by
          simpa [hq] using hle
      _ = (1 - (2 : ℝ) ^ (s - β))⁻¹ * (max a u) ^ τ := by
          rw [hmax, hτdef]
      _ ≤ ((1 - (2 : ℝ) ^ (s - β))⁻¹ + (1 - (1 / 2 : ℝ) ^ s)⁻¹) *
            (max a u) ^ (s - β) := by
          have h1 : 0 ≤ ((2 : ℝ) ^ (s - β)) := Real.rpow_nonneg (by norm_num) _
          have h2 : 0 < 1 - (2 : ℝ) ^ (s - β) := by
            have hlt : (2 : ℝ) ^ (s - β) < 1 :=
              Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by simpa [hτdef] using hτ)
            linarith
          have hnonneg : 0 ≤ (1 - (2 : ℝ) ^ (s - β))⁻¹ * (max a u) ^ τ := by positivity
          have hge : (1 - (2 : ℝ) ^ (s - β))⁻¹ ≤
              (1 - (2 : ℝ) ^ (s - β))⁻¹ + (1 - (1 / 2 : ℝ) ^ s)⁻¹ := by
            have hs' : 0 < 1 - (1 / 2 : ℝ) ^ s := one_sub_half_rpow_pos hs
            have : 0 ≤ (1 - (1 / 2 : ℝ) ^ s)⁻¹ := by positivity
            linarith
          calc (1 - (2 : ℝ) ^ (s - β))⁻¹ * (max a u) ^ τ
              = (1 - (2 : ℝ) ^ (s - β))⁻¹ * (max a u) ^ (s - β) := by rw [hτdef]
            _ ≤ ((1 - (2 : ℝ) ^ (s - β))⁻¹ + (1 - (1 / 2 : ℝ) ^ s)⁻¹) *
                  (max a u) ^ (s - β) :=
                mul_le_mul_of_nonneg_right hge (Real.rpow_nonneg (by positivity) _)
  · -- `u < a`
    have hua : u < a := lt_of_not_ge hau
    have hapos : 0 < a := ha
    have hexa : ∃ n : ℕ, L * q ^ n < a := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos ha hL) (by norm_num : q < 1)
      refine ⟨n, ?_⟩
      have hlt : L * q ^ n < L * (a / L) := mul_lt_mul_of_pos_left hn hL
      rwa [mul_div_cancel₀ _ hL.ne'] at hlt
    set Ka : ℕ := Nat.find hexa with hKadef
    have hKaspec : L * q ^ Ka < a := Nat.find_spec hexa
    have hKamin : ∀ m < Ka, a ≤ L * q ^ m := fun m hm => not_lt.mp (Nat.find_min hexa hm)
    have hKa_le_K : Ka ≤ K := by
      by_contra h
      have hKlt : K < Ka := by omega
      have hKa_ge : a ≤ L * q ^ K := hKamin K hKlt
      have hle : L * q ^ K ≤ u := hKspec
      linarith
    -- split the range `K` at `Ka`
    rw [show K = Ka + (K - Ka) by omega, Finset.sum_range_add]
    have hleft : (∑ n ∈ Finset.range Ka,
        (a + L * q ^ n) ^ (-β) * (L * q ^ n) ^ s) ≤
        (1 - (2 : ℝ) ^ (s - β))⁻¹ * a ^ (s - β) := by
      have hpre : ∀ n ∈ Finset.range Ka,
          (a + L * q ^ n) ^ (-β) * (L * q ^ n) ^ s ≤ (L * q ^ n) ^ τ := by
        intro n hn
        have hnlt : n < Ka := Finset.mem_range.mp hn
        have hr : a ≤ L * q ^ n := hKamin n hnlt
        have hbase : L * q ^ n ≤ a + L * q ^ n := by linarith
        have hrpos : 0 < L * q ^ n := lt_of_lt_of_le hapos hr
        have hpow : (a + L * q ^ n) ^ (-β) ≤ (L * q ^ n) ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos hrpos hbase (by linarith)
        have hmul := mul_le_mul_of_nonneg_right hpow
          (Real.rpow_nonneg (mul_nonneg hL.le (pow_nonneg hq0 n)) s)
        have hcomb : (L * q ^ n) ^ (-β) * (L * q ^ n) ^ s = (L * q ^ n) ^ τ := by
          rw [← Real.rpow_add hrpos (-β) s]
          congr 1
          rw [hτdef]; ring
        rw [hcomb] at hmul
        exact hmul
      have hbound := Finset.sum_le_sum hpre
      have hle := dyadic_pow_prefix_finset_le hL ha hτ hKamin
      have hle' : (∑ n ∈ Finset.range Ka, (L * q ^ n) ^ τ) ≤
          (1 - (2 : ℝ) ^ τ)⁻¹ * a ^ τ := by
        simpa [hq] using hle
      calc (∑ n ∈ Finset.range Ka, (a + L * q ^ n) ^ (-β) * (L * q ^ n) ^ s)
          ≤ ∑ n ∈ Finset.range Ka, (L * q ^ n) ^ τ := hbound
        _ ≤ (1 - (2 : ℝ) ^ τ)⁻¹ * a ^ τ := hle'
        _ = (1 - (2 : ℝ) ^ (s - β))⁻¹ * a ^ (s - β) := by rw [hτdef]
    have hright : (∑ j ∈ Finset.range (K - Ka),
        (a + L * q ^ (Ka + j)) ^ (-β) * (L * q ^ (Ka + j)) ^ s) ≤
        (1 - (1 / 2 : ℝ) ^ s)⁻¹ * a ^ (s - β) := by
      have hterm : ∀ j ∈ Finset.range (K - Ka),
          (a + L * q ^ (Ka + j)) ^ (-β) * (L * q ^ (Ka + j)) ^ s ≤
            a ^ (-β) * ((1 / 2 : ℝ) ^ s) ^ j * (L * q ^ Ka) ^ s := by
        intro j _hj
        have hpow_split : L * q ^ (Ka + j) = (L * q ^ Ka) * q ^ j := by
          rw [pow_add]; ring
        have hqj : q ^ j ≤ 1 := pow_le_one₀ hq0 hq1.le
        have hprod : L * q ^ (Ka + j) < a := by
          rw [hpow_split]
          calc (L * q ^ Ka) * q ^ j ≤ (L * q ^ Ka) * 1 :=
                mul_le_mul_of_nonneg_left hqj (by positivity)
            _ = L * q ^ Ka := mul_one _
            _ < a := hKaspec
        have h1 : (a + L * q ^ (Ka + j)) ^ (-β) ≤ a ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos ha (by
            have : 0 ≤ L * q ^ (Ka + j) :=
              mul_nonneg hL.le (pow_nonneg hq0 _)
            linarith) (by linarith)
        have h2 : (L * q ^ (Ka + j)) ^ s = (L * q ^ Ka) ^ s * ((1 / 2 : ℝ) ^ s) ^ j := by
          rw [hpow_split, Real.mul_rpow (by positivity) (pow_nonneg hq0 j),
            half_pow_rpow s j]
        rw [h2]
        have hmul := mul_le_mul_of_nonneg_right h1
          (mul_nonneg (Real.rpow_nonneg (by positivity) s) (pow_nonneg (half_rpow_nonneg s) j))
        -- rearrange
        calc (a + L * q ^ (Ka + j)) ^ (-β) * ((L * q ^ Ka) ^ s * ((1 / 2 : ℝ) ^ s) ^ j)
            ≤ a ^ (-β) * ((L * q ^ Ka) ^ s * ((1 / 2 : ℝ) ^ s) ^ j) := by
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = a ^ (-β) * ((1 / 2 : ℝ) ^ s) ^ j * (L * q ^ Ka) ^ s := by ring
      have hbound := Finset.sum_le_sum hterm
      have hgeom : Summable (fun j : ℕ => ((1 / 2 : ℝ) ^ s) ^ j) :=
        summable_geometric_of_lt_one (half_rpow_nonneg s) (half_rpow_lt_one hs)
      have hsum_le : (∑ j ∈ Finset.range (K - Ka), ((1 / 2 : ℝ) ^ s) ^ j) ≤
          (1 - (1 / 2 : ℝ) ^ s)⁻¹ := by
        have h := hgeom.sum_le_tsum (Finset.range (K - Ka))
          (fun j _ => pow_nonneg (half_rpow_nonneg s) j)
        rw [tsum_geometric_of_lt_one (half_rpow_nonneg s) (half_rpow_lt_one hs)] at h
        exact h
      have hfac : 0 ≤ a ^ (-β) * (L * q ^ Ka) ^ s := by positivity
      calc (∑ j ∈ Finset.range (K - Ka),
            (a + L * q ^ (Ka + j)) ^ (-β) * (L * q ^ (Ka + j)) ^ s)
          ≤ ∑ j ∈ Finset.range (K - Ka),
              a ^ (-β) * ((1 / 2 : ℝ) ^ s) ^ j * (L * q ^ Ka) ^ s := hbound
        _ = (a ^ (-β) * (L * q ^ Ka) ^ s) *
              ∑ j ∈ Finset.range (K - Ka), ((1 / 2 : ℝ) ^ s) ^ j := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; ring
        _ ≤ (a ^ (-β) * (L * q ^ Ka) ^ s) * (1 - (1 / 2 : ℝ) ^ s)⁻¹ :=
            mul_le_mul_of_nonneg_left hsum_le hfac
        _ ≤ (a ^ (-β) * a ^ s) * (1 - (1 / 2 : ℝ) ^ s)⁻¹ := by
            have hpow_le : (L * q ^ Ka) ^ s ≤ a ^ s :=
              Real.rpow_le_rpow (mul_nonneg hL.le (pow_nonneg hq0 _)) hKaspec.le hs.le
            have hfac2 : 0 ≤ (1 - (1 / 2 : ℝ) ^ s)⁻¹ := by
              have hs' : 0 < 1 - (1 / 2 : ℝ) ^ s := one_sub_half_rpow_pos hs
              positivity
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg ha.le _)) hfac2
        _ = (1 - (1 / 2 : ℝ) ^ s)⁻¹ * a ^ (s - β) := by
            have hcomb : a ^ (-β) * a ^ s = a ^ τ := by
              rw [hτdef, ← Real.rpow_add ha]
              congr 1; ring
            rw [hcomb]
            rw [show a ^ τ = a ^ (s - β) by rw [hτdef]]
            ring
    have hmax : max a u = a := max_eq_left hua.le
    have htotal := add_le_add hleft hright
    refine htotal.trans ?_
    rw [← hτdef, ← hq, hmax]
    apply le_of_eq
    ring


end RieszChaos.ProofsB.S11
