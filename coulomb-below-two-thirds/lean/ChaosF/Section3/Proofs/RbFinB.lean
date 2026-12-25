module

public import ChaosF.Section3.Proofs.RbHigh
public import ChaosF.Section3.Proofs.RbLow
public import ChaosF.Section3.Proofs.RbLow2

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset
open Entries VisitTest

variable {N : ℕ}

lemma rch_eP_pos : (0 : ℝ) < eP := by unfold eP eta; norm_num

lemma rch_isLevel_nonneg {g : ℝ} (hg : IsLevel N g) : 0 ≤ g := hg.1.1

lemma rch_isLevel_le {g : ℝ} (hg : IsLevel N g) : g ≤ EStar := hg.1.2

theorem rch_lev (N : ℕ) (hN : 2 ≤ N) (l : ℕ) (h : (2 : ℝ) ^ l ≤ sc (EStar * eP) N) :
    ∃ g : ℝ, IsLevel N g ∧ sc (g * eP) N = (2 : ℝ) ^ l ∧ 0 ≤ g ∧ g ≤ EStar := by
  have hP := rch_eP_pos
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) < N := by linarith
  have h2l : (1 : ℝ) ≤ (2 : ℝ) ^ l := one_le_pow₀ (by norm_num)
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.logb (N : ℝ) ((2 : ℝ) ^ l) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; exact Real.logb_nonneg hN1 h2l
  have hyE : y ≤ EStar * eP := by
    rw [hy, Real.logb_le_iff_le_rpow hN1 (by positivity)]
    unfold sc at h
    exact h
  have hval : sc (y / eP * eP) N = (2 : ℝ) ^ l := by
    rw [div_mul_cancel₀ y hP.ne', hy]
    unfold sc
    exact Real.rpow_logb (by linarith) (ne_of_gt hN1) (by positivity)
  refine ⟨y / eP, ⟨⟨div_nonneg hy0 hP.le, (div_le_iff₀ hP).2 hyE⟩, Or.inr ⟨l, hval⟩⟩, hval,
    div_nonneg hy0 hP.le, (div_le_iff₀ hP).2 hyE⟩

lemma rch_div_le (N : ℕ) (hN : 2 ≤ N) (x c Q : ℝ) (hQ : 0 ≤ Q)
    (h : c * sc (eD x) N ≤ Q * sc (ed0 + 2 * cStar * eP) N) :
    c ≤ Q * sc (max (2 * cStar - x) 0 * eP) N := by
  have hP := rch_eP_pos
  have hpos : 0 < sc (eD x) N := rch_sc_pos N hN _
  have hkey : sc (ed0 + 2 * cStar * eP) N / sc (eD x) N = sc ((2 * cStar - x) * eP) N := by
    rw [rch_sc_div N hN]
    congr 1
    unfold eD
    ring
  have h1 : c ≤ Q * sc (ed0 + 2 * cStar * eP) N / sc (eD x) N := by
    rw [le_div_iff₀ hpos]
    exact h
  rw [mul_div_assoc, hkey] at h1
  have h2 : sc ((2 * cStar - x) * eP) N ≤ sc (max (2 * cStar - x) 0 * eP) N :=
    rch_sc_mono N (by omega) (mul_le_mul_of_nonneg_right (le_max_left _ _) hP.le)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hQ)

lemma rch_pow_mono (L k S c : ℝ) (a b : ℕ) (hL : 1 ≤ L) (hk : 0 ≤ k) (hS : 0 ≤ S) (hc : 0 ≤ c)
    (hab : a ≤ b) : c * L ^ a * k * S ≤ c * L ^ b * k * S :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hab) hc) hk) hS

lemma rch_reach_le (D : Block N) (H : Entries N) (t g : ℝ) :
    ((H.reach D t g).card : ℝ) ≤
      ((Finset.univ.filter fun j => D.kind j = .medium ∧ sc (eD g) N ≤ H.Amax D t j).card : ℝ) +
      ((Finset.univ.filter fun j => D.kind j = .primary ∧ sc (eD g) N ≤ H.Amax D t j).card : ℝ) := by
  have hc : ∀ c : Cls, c ≠ .secondary → c = .primary ∨ c = .medium := by
    intro c hc; cases c <;> simp_all
  have hsub : H.reach D t g ⊆ (Finset.univ.filter fun j => D.kind j = .medium ∧ sc (eD g) N ≤ H.Amax D t j) ∪
      (Finset.univ.filter fun j => D.kind j = .primary ∧ sc (eD g) N ≤ H.Amax D t j) := by
    intro j hj
    simp only [Entries.reach, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
    obtain ⟨hk, hP⟩ := hj
    rcases hc (D.kind j) hk with h | h
    · exact Or.inr ⟨h, hP⟩
    · exact Or.inl ⟨h, hP⟩
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact_mod_cast h

theorem rch_c1 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (hpadpos : 0 < pad)
    (hM : rch_MixedStmt ζ hζ T pad Cf cf m₀ m₁) (hV : rch_VelStmt ζ hζ T pad Cf cf m₀ m₁)
    (hW : rch_WeightedStmt ζ hζ T pad Cf cf m₀ m₁) :
    ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ Ks Λ₀ : ℝ, 0 < Ks ∧ 0 < Λ₀ ∧
      ∀ Cs : ℝ, 0 < Cs → ∃ C : ℝ, 0 < C ∧ ∃ m' N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      ForestOK₁ D.φ D.t₀ D.β D.k (D.γ 0) m m₀ Ks (Λ₀ * logScale N ^ m) Cs →
      ListOK D.φ D.t₀ (D.γ 0) D.O m m₀ Ks (1 / 10000) rch_delta Cs →
      ∀ g : ℝ, IsLevel N g →
      ((H.reach D t g).card : ℝ) ≤ C * logScale N ^ m' * D.k * sc (max (2 * cStar - g) 0 * eP) N := by
  obtain ⟨m, hm⟩ := rch_high ζ hζ T pad Cf cf m₀ m₁ hpadpos hM hV hW
  refine ⟨m, fun K CR hK hCR => ?_⟩
  obtain ⟨Ks, Λ₀, hKs, hΛ, hS⟩ := hm K CR hK hCR
  refine ⟨Ks, Λ₀, hKs, hΛ, fun Cs hCs => ?_⟩
  obtain ⟨C, hC, m', N₀, hHi⟩ := hS Cs hCs
  obtain ⟨Cm, hCm, mM, N₀M, hMed⟩ := rch_low_medium ζ hζ T pad Cf cf m₀ m₁ hM K CR hK hCR
  obtain ⟨Cp, hCp, mP, N₀P, hPr⟩ := rch_low_primary ζ hζ T pad Cf cf m₀ m₁ hpadpos hM K CR hK hCR
  refine ⟨C + m₀ * Cp + m₀ * Cm, ?_, max (max m' mM) mP, max (max N₀ N₀M) N₀P, ?_⟩
  · have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) m₀) hCp.le
    have h2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) m₀) hCm.le
    linarith
  intro f N hN0 hN2 D hζD hR H hHist n t hP hF hL g hg
  have h1 : N₀ ≤ N := le_trans (le_trans (le_max_left N₀ N₀M) (le_max_left _ N₀P)) hN0
  have h2 : N₀M ≤ N := le_trans (le_trans (le_max_right N₀ N₀M) (le_max_left _ N₀P)) hN0
  have h3 : N₀P ≤ N := le_trans (le_max_right _ N₀P) hN0
  have hk0 : 0 ≤ D.k := by
    have hk := hR.k_low
    have hl : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
    linarith
  have hL1 : 1 ≤ logScale N := rch_logScale_one_le N hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hS0 : 0 ≤ sc (max (2 * cStar - g) 0 * eP) N := (rch_sc_pos N hN2 _).le
  have hm0 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg m₀
  have hg0 : 0 ≤ g := rch_isLevel_nonneg hg
  have hpM : m' ≤ max (max m' mM) mP := le_trans (le_max_left _ _) (le_max_left _ _)
  have hmM : mM ≤ max (max m' mM) mP := le_trans (le_max_right _ _) (le_max_left _ _)
  have hmP : mP ≤ max (max m' mM) mP := le_max_right _ _
  have hmedB : ((Finset.univ.filter fun j => D.kind j = .medium ∧ sc (eD g) N ≤ H.Amax D t j).card : ℝ) ≤
      (m₀ * Cm) * logScale N ^ (max (max m' mM) mP) * D.k * sc (max (2 * cStar - g) 0 * eP) N := by
    have hQ : 0 ≤ (m₀ : ℝ) * (Cm * logScale N ^ mM * D.k) :=
      mul_nonneg hm0 (mul_nonneg (mul_nonneg hCm.le (pow_nonneg hL0 _)) hk0)
    have hd := rch_div_le N hN2 g _ _ hQ
      ((hMed f N h2 hN2 D hζD hR H hHist n t hP g hg0).trans_eq (by ring))
    calc _ ≤ _ := hd
      _ = (m₀ * Cm) * logScale N ^ mM * D.k * sc (max (2 * cStar - g) 0 * eP) N := by ring
      _ ≤ _ := rch_pow_mono _ _ _ _ _ _ hL1 hk0 hS0 (mul_nonneg hm0 hCm.le) hmM
  have hprB : ((Finset.univ.filter fun j => D.kind j = .primary ∧ sc (eD g) N ≤ H.Amax D t j).card : ℝ) ≤
      (C + m₀ * Cp) * logScale N ^ (max (max m' mM) mP) * D.k * sc (max (2 * cStar - g) 0 * eP) N := by
    have hnn : 0 ≤ (m₀ : ℝ) * Cp * logScale N ^ (max (max m' mM) mP) * D.k *
        sc (max (2 * cStar - g) 0 * eP) N :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hm0 hCp.le) (pow_nonneg hL0 _)) hk0) hS0
    have hexp : (C + m₀ * Cp) * logScale N ^ (max (max m' mM) mP) * D.k *
        sc (max (2 * cStar - g) 0 * eP) N =
        C * logScale N ^ (max (max m' mM) mP) * D.k * sc (max (2 * cStar - g) 0 * eP) N +
        (m₀ : ℝ) * Cp * logScale N ^ (max (max m' mM) mP) * D.k *
          sc (max (2 * cStar - g) 0 * eP) N := by ring
    rw [hexp]
    rcases le_total cStar g with hgc | hgc
    · have hA := hHi f N h1 hN2 D hζD hR H hHist n t hP hF hL g hg hgc
      have hB := rch_pow_mono _ _ _ _ _ _ hL1 hk0 hS0 hC.le hpM
      linarith
    · have hPr' := hPr f N h3 hN2 D hζD hR H hHist n t hP g hg0 hgc
      have hQ : 0 ≤ (m₀ : ℝ) * (Cp * logScale N ^ mP * D.k) :=
        mul_nonneg hm0 (mul_nonneg (mul_nonneg hCp.le (pow_nonneg hL0 _)) hk0)
      have hd := rch_div_le N hN2 g _ _ hQ (hPr'.trans_eq (by ring))
      have hB' : (m₀ : ℝ) * Cp * logScale N ^ mP * D.k * sc (max (2 * cStar - g) 0 * eP) N ≤
          (m₀ : ℝ) * Cp * logScale N ^ (max (max m' mM) mP) * D.k * sc (max (2 * cStar - g) 0 * eP) N :=
        rch_pow_mono _ _ _ _ _ _ hL1 hk0 hS0 (mul_nonneg hm0 hCp.le) hmP
      have hCnn : 0 ≤ C * logScale N ^ (max (max m' mM) mP) * D.k * sc (max (2 * cStar - g) 0 * eP) N :=
        mul_nonneg (mul_nonneg (mul_nonneg hC.le (pow_nonneg hL0 _)) hk0) hS0
      have hd' : _ ≤ (m₀ : ℝ) * (Cp * logScale N ^ mP * D.k) * sc (max (2 * cStar - g) 0 * eP) N := hd
      have hd2 : (m₀ : ℝ) * (Cp * logScale N ^ mP * D.k) * sc (max (2 * cStar - g) 0 * eP) N =
          (m₀ : ℝ) * Cp * logScale N ^ mP * D.k * sc (max (2 * cStar - g) 0 * eP) N := by ring
      linarith
  calc _ ≤ _ := rch_reach_le D H t g
    _ ≤ _ := add_le_add hmedB hprB
    _ = (C + m₀ * Cp + m₀ * Cm) * logScale N ^ (max (max m' mM) mP) * D.k *
          sc (max (2 * cStar - g) 0 * eP) N := by ring

end ChaosF.Proofs
