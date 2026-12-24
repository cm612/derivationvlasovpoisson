module

public import ChaosF.Section3.Proofs.GvFinalTree
public import ChaosF.Section3.Proofs.GvHit
public import ChaosF.Section3.Proofs.GvLinkCover

/-! # Part F, Section 3: the group visit mean (proof of `group_visit_mean`, L1554-1579)

The proof assembles the tree bound (`gz_tree_main`), the fibre bounds of the two visit sets (`gt_hit₂`, `gt_hit_vel`
for the near-free vertex maps `gm_nearfree_unif`), the cover of the links (`gl_cover`) and the flows of the tree edges.
The constant `c = 1/50` and the constant `C` are finite sums over `n < m₀`. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

theorem group_visit_mean_proof (T pad Cf cf K c₁ : ℝ) (hK : 0 < K) (hc₁ : 0 < c₁) (m m₀ : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ n : ℕ, n < m₀ → ∀ parent : Fin n → Fin (n + 1), (∀ u, (parent u).val < u.val + 1) →
      ∀ i₁ i₂ : Fin (n + 1), ∀ τ τ' : VisitTest, τ.Ok φ t₀ N m → τ'.Ok φ t₀ N m →
        let μ := Measure.pi fun _ : Fin (n + 1) => markLaw f t₀
        let tree : Set (Fin (n + 1) → Phase) := {y | ∀ u : Fin n, Linked φ N t₀ (y (parent u)) (y u.succ)}
        (∀ D' : ℝ, sc (2 * eH) N * (N : ℝ) ^ c₁ ≤ D' →
          (N : ℝ≥0∞) ^ (n + 1) * μ (tree ∩ {y | τ.Hit₂ φ t₀ K D' τ' (y i₁) (y i₂)}) ≤ ENNReal.ofReal (C * N * τ.mean₂ D' τ' * (N : ℝ) ^ (-c * n))) ∧
        ∀ (v : Pos) (R : ℝ), 0 < R →
          (N : ℝ≥0∞) ^ (n + 1) * μ (tree ∩ {y | ‖(y i₁).2 - v‖ ≤ R ∧ ∃ u, τ.Hit φ t₀ K u (y i₂)}) ≤
            ENNReal.ofReal (C * N * (τ.len * τ.B ^ 2 * τ.U * R ^ 3) * (N : ℝ) ^ (-c * n)) := by
  by_cases hgood : 0 < pad ∧ 0 < Cf
  swap
  · exact ⟨1, 1, one_pos, one_pos, 0, fun f hf => absurd ⟨hf.pad_pos, hf.C_pos⟩ hgood⟩
  obtain ⟨hpad, hCf⟩ := hgood
  obtain ⟨Cfl, H₀, hCfl, hH₀, hflow⟩ := gn_flow T pad Cf cf hpad
  choose Cu hCu0 hCu using fun n : ℕ => gm_nearfree_unif n Cfl hCfl.le
  have hpairE := fun n : ℕ => gt_hit₂ T pad Cf cf K c₁ (Cu n) hK hc₁ (hCu0 n) m
  choose C2 hC2 N2 hN2 using hpairE
  have helE := fun n : ℕ => gt_hit_vel T pad Cf cf K (Cu n) hK (hCu0 n) m
  choose Cv hCv Nv hNv using helE
  obtain ⟨CL, hCL, NL, hNL⟩ := gl_cover T pad Cf cf
  obtain ⟨NH, hNH⟩ := gz_sc_small (min (pad / 6) (min H₀ 1)) (lt_min (by linarith) (lt_min hH₀ one_pos))
  obtain ⟨Cfin, hCfin⟩ : ∃ Cfin : ℝ, Cfin = 1 + ∑ n ∈ Finset.range m₀,
      (Cf ^ (n + 1) * C2 n * (sp_C0 ^ 2 * CL) ^ n + Cf ^ (n + 1) * Cv n * (sp_C0 ^ 2 * CL) ^ n) := ⟨_, rfl⟩
  have hKp : ∀ j : ℕ, 0 ≤ Cf ^ (j + 1) * C2 j * (sp_C0 ^ 2 * CL) ^ j := fun j =>
    mul_nonneg (mul_nonneg (pow_nonneg hCf.le _) (hC2 j).le) (pow_nonneg (mul_nonneg (sq_nonneg _) hCL.le) _)
  have hKv : ∀ j : ℕ, 0 ≤ Cf ^ (j + 1) * Cv j * (sp_C0 ^ 2 * CL) ^ j := fun j =>
    mul_nonneg (mul_nonneg (pow_nonneg hCf.le _) (hCv j).le) (pow_nonneg (mul_nonneg (sq_nonneg _) hCL.le) _)
  have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range m₀,
      (Cf ^ (n + 1) * C2 n * (sp_C0 ^ 2 * CL) ^ n + Cf ^ (n + 1) * Cv n * (sp_C0 ^ 2 * CL) ^ n) :=
    Finset.sum_nonneg fun j _ => add_nonneg (hKp j) (hKv j)
  have hCfin_pos : 0 < Cfin := by rw [hCfin]; linarith
  have hKle : ∀ n : ℕ, n < m₀ → Cf ^ (n + 1) * C2 n * (sp_C0 ^ 2 * CL) ^ n ≤ Cfin ∧
      Cf ^ (n + 1) * Cv n * (sp_C0 ^ 2 * CL) ^ n ≤ Cfin := by
    intro n hn
    have hs := Finset.single_le_sum (f := fun j => Cf ^ (j + 1) * C2 j * (sp_C0 ^ 2 * CL) ^ j +
      Cf ^ (j + 1) * Cv j * (sp_C0 ^ 2 * CL) ^ j) (fun j _ => add_nonneg (hKp j) (hKv j))
      (Finset.mem_range.2 hn)
    have hs' : Cf ^ (n + 1) * C2 n * (sp_C0 ^ 2 * CL) ^ n + Cf ^ (n + 1) * Cv n * (sp_C0 ^ 2 * CL) ^ n ≤
        ∑ j ∈ Finset.range m₀, (Cf ^ (j + 1) * C2 j * (sp_C0 ^ 2 * CL) ^ j +
          Cf ^ (j + 1) * Cv j * (sp_C0 ^ 2 * CL) ^ j) := hs
    have h1 := hKp n
    have h2 := hKv n
    rw [hCfin]
    constructor <;> linarith
  refine ⟨Cfin, 1 / 50, hCfin_pos, by norm_num, 2 + NL + NH + ∑ n ∈ Finset.range m₀, (N2 n + Nv n), ?_⟩
  intro f hf φ hφ N hNN hN t₀ ht₀ n hn parent hpar i₁ i₂ τ τ' hτ hτ'
  intro μ tree
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hNL' : NL ≤ N := by omega
  have hNH' : NH ≤ N := by omega
  have hsum2 : N2 n + Nv n ≤ ∑ j ∈ Finset.range m₀, (N2 j + Nv j) :=
    Finset.single_le_sum (f := fun j => N2 j + Nv j) (fun j _ => Nat.zero_le _) (Finset.mem_range.2 hn)
  have hN2n : N2 n ≤ N := by omega
  have hNvn : Nv n ≤ N := by omega
  have hHsmall : sc eH N ≤ min (pad / 6) (min H₀ 1) := hNH N hNH' (by omega)
  have hH0 : 0 < sc eH N := Real.rpow_pos_of_pos hN0 _
  have hHle1 : sc eH N ≤ 1 := le_trans hHsmall (le_trans (min_le_right _ _) (min_le_right _ _))
  have hHH0 : sc eH N ≤ H₀ := le_trans hHsmall (le_trans (min_le_right _ _) (min_le_left _ _))
  have hH6 : sc eH N ≤ pad / 6 := le_trans hHsmall (min_le_left _ _)
  have hNpad : 3 * sc eH N < pad := by linarith
  have hNpad2 : 3 * sc eH N ≤ pad / 2 := by linarith
  obtain ⟨ι, hι, s, ρ₁, ρ₂, hs, hρ₁, hρ₂, hcov, hσ⟩ := hNL f hf φ hφ N hNL' t₀ ht₀
  have hpos := gz_ok_pos φ t₀ N m hN τ hτ
  have hpos' := gz_ok_pos φ t₀ N m hN τ' hτ'
  have hCLn : 0 ≤ CL := hCL.le
  refine ⟨?_, ?_⟩
  · intro D' hD
    have hmeas : MeasurableSet {y : Fin (n + 1) → Phase | τ.Hit₂ φ t₀ K D' τ' (y i₁) (y i₂)} :=
      (gz_hit2_closed (Y := Fin (n + 1) → Phase) T pad f φ hφ t₀ ht₀ N m τ τ' hτ hτ' hNpad hpad K D'
        (fun y : Fin (n + 1) → Phase => y i₁) (fun y : Fin (n + 1) → Phase => y i₂)
        (continuous_apply i₁) (continuous_apply i₂)).measurableSet
    have hM : ∀ E : ι → (Phase ≃ᵐ Phase), (∀ k, ⇑(E k) = φ (t₀ + s k) t₀) → ∀ κ : Fin n → ι, ∀ w : Fin n → Phase,
        volume {z : Phase | gmTree n (fun u => E (κ u)) parent (z, w) ∈
          {y : Fin (n + 1) → Phase | τ.Hit₂ φ t₀ K D' τ' (y i₁) (y i₂)}} ≤ ENNReal.ofReal (C2 n * τ.mean₂ D' τ') := by
      intro E hE κ w
      exact hN2 n f hf φ hφ N hN2n hN t₀ ht₀ τ τ' hτ hτ' D' hD
        (fun z => gmTree n (fun u => E (κ u)) parent (z, w) i₁)
        (fun z => gmTree n (fun u => E (κ u)) parent (z, w) i₂)
        (gz_fibre T pad Cf cf f hf φ hφ t₀ ht₀ N hNpad H₀ Cfl (hflow f hf φ hφ) hHH0 hHle1 hH0 n parent hpar ι s hs
          (Cu n) (hCu n) E hE κ w i₁)
        (gz_fibre T pad Cf cf f hf φ hφ t₀ ht₀ N hNpad H₀ Cfl (hflow f hf φ hφ) hHH0 hHle1 hH0 n parent hpar ι s hs
          (Cu n) (hCu n) E hE κ w i₂)
    have hDpos : 0 < D' := lt_of_lt_of_le
      (mul_pos (Real.rpow_pos_of_pos hN0 (2 * eH)) (Real.rpow_pos_of_pos hN0 c₁)) hD
    have hX : 0 ≤ τ.mean₂ D' τ' := gz_mean2_nonneg D' hDpos τ τ'
      hpos.2.2.le hpos'.2.2.le hpos.2.1.le hpos'.2.1.le
    have key := gz_tree_main T pad Cf cf f hf φ hφ t₀ ht₀ N hN H₀ hNpad hNpad2 n parent hpar
      (C2 n) (τ.mean₂ D' τ') (hC2 n).le hX CL hCLn ι s ρ₁ ρ₂ hs hρ₁ hρ₂ hcov hσ
      {y : Fin (n + 1) → Phase | τ.Hit₂ φ t₀ K D' τ' (y i₁) (y i₂)} hmeas hM
    rw [← ENNReal.ofReal_natCast N]
    refine le_trans key (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨hK1, _⟩ := hKle n hn
    have hP : 0 ≤ (N : ℝ) * τ.mean₂ D' τ' * (N : ℝ) ^ (-(1 / 50 : ℝ) * (n : ℝ)) :=
      mul_nonneg (mul_nonneg hN0.le hX) (Real.rpow_nonneg hN0.le _)
    have hKn : 0 ≤ Cf ^ (n + 1) * C2 n * (sp_C0 ^ 2 * CL) ^ n := hKp n
    calc Cf ^ (n + 1) * C2 n * (sp_C0 ^ 2 * CL) ^ n * τ.mean₂ D' τ' * (N : ℝ) * (N : ℝ) ^ (-(1 / 50 : ℝ) * (n : ℝ))
        = (Cf ^ (n + 1) * C2 n * (sp_C0 ^ 2 * CL) ^ n) * ((N : ℝ) * τ.mean₂ D' τ' * (N : ℝ) ^ (-(1 / 50 : ℝ) * (n : ℝ))) := by ring
      _ ≤ Cfin * ((N : ℝ) * τ.mean₂ D' τ' * (N : ℝ) ^ (-(1 / 50 : ℝ) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hK1 hP
      _ = Cfin * (N : ℝ) * τ.mean₂ D' τ' * (N : ℝ) ^ (-(1 / 50 : ℝ) * (n : ℝ)) := by ring
  · intro v R hR
    have hmeas : MeasurableSet {y : Fin (n + 1) → Phase | ‖(y i₁).2 - v‖ ≤ R ∧ ∃ u, τ.Hit φ t₀ K u (y i₂)} :=
      (gz_vel_closed (Y := Fin (n + 1) → Phase) T pad f φ hφ t₀ ht₀ N m τ hτ hNpad hpad K
        (fun y : Fin (n + 1) → Phase => y i₁) (fun y : Fin (n + 1) → Phase => y i₂)
        (continuous_apply i₁) (continuous_apply i₂) v R).measurableSet
    have hM : ∀ E : ι → (Phase ≃ᵐ Phase), (∀ k, ⇑(E k) = φ (t₀ + s k) t₀) → ∀ κ : Fin n → ι, ∀ w : Fin n → Phase,
        volume {z : Phase | gmTree n (fun u => E (κ u)) parent (z, w) ∈
          {y : Fin (n + 1) → Phase | ‖(y i₁).2 - v‖ ≤ R ∧ ∃ u, τ.Hit φ t₀ K u (y i₂)}} ≤
          ENNReal.ofReal (Cv n * (τ.len * τ.B ^ 2 * τ.U * R ^ 3)) := by
      intro E hE κ w
      exact hNv n f hf φ hφ N hNvn hN t₀ ht₀ τ hτ
        (fun z => gmTree n (fun u => E (κ u)) parent (z, w) i₁)
        (fun z => gmTree n (fun u => E (κ u)) parent (z, w) i₂)
        (gz_fibre T pad Cf cf f hf φ hφ t₀ ht₀ N hNpad H₀ Cfl (hflow f hf φ hφ) hHH0 hHle1 hH0 n parent hpar ι s hs
          (Cu n) (hCu n) E hE κ w i₁)
        (gz_fibre T pad Cf cf f hf φ hφ t₀ ht₀ N hNpad H₀ Cfl (hflow f hf φ hφ) hHH0 hHle1 hH0 n parent hpar ι s hs
          (Cu n) (hCu n) E hE κ w i₂) v R hR
    have hX : 0 ≤ τ.len * τ.B ^ 2 * τ.U * R ^ 3 :=
      mul_nonneg (mul_nonneg (mul_nonneg hpos.2.2.le (sq_nonneg _)) hpos.2.1.le) (pow_nonneg hR.le 3)
    have key := gz_tree_main T pad Cf cf f hf φ hφ t₀ ht₀ N hN H₀ hNpad hNpad2 n parent hpar
      (Cv n) (τ.len * τ.B ^ 2 * τ.U * R ^ 3) (hCv n).le hX CL hCLn ι s ρ₁ ρ₂ hs hρ₁ hρ₂ hcov hσ
      {y : Fin (n + 1) → Phase | ‖(y i₁).2 - v‖ ≤ R ∧ ∃ u, τ.Hit φ t₀ K u (y i₂)} hmeas hM
    rw [← ENNReal.ofReal_natCast N]
    refine le_trans key (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨_, hK2⟩ := hKle n hn
    have hP : 0 ≤ (N : ℝ) * (τ.len * τ.B ^ 2 * τ.U * R ^ 3) * (N : ℝ) ^ (-(1 / 50 : ℝ) * (n : ℝ)) :=
      mul_nonneg (mul_nonneg hN0.le hX) (Real.rpow_nonneg hN0.le _)
    have hKn : 0 ≤ Cf ^ (n + 1) * Cv n * (sp_C0 ^ 2 * CL) ^ n := hKv n
    calc Cf ^ (n + 1) * Cv n * (sp_C0 ^ 2 * CL) ^ n * (τ.len * τ.B ^ 2 * τ.U * R ^ 3) * (N : ℝ) *
          (N : ℝ) ^ (-(1 / 50 : ℝ) * (n : ℝ))
        = (Cf ^ (n + 1) * Cv n * (sp_C0 ^ 2 * CL) ^ n) *
          ((N : ℝ) * (τ.len * τ.B ^ 2 * τ.U * R ^ 3) * (N : ℝ) ^ (-(1 / 50 : ℝ) * (n : ℝ))) := by ring
      _ ≤ Cfin * ((N : ℝ) * (τ.len * τ.B ^ 2 * τ.U * R ^ 3) * (N : ℝ) ^ (-(1 / 50 : ℝ) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hK2 hP
      _ = Cfin * (N : ℝ) * (τ.len * τ.B ^ 2 * τ.U * R ^ 3) * (N : ℝ) ^ (-(1 / 50 : ℝ) * (n : ℝ)) := by ring

end ChaosF.Proofs

end
