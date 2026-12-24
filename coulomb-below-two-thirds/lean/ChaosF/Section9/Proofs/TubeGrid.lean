module
public import ChaosF.Section3.Proofs.VisitCounts

/-! The reference-path part of the checked Section 3 grid construction,
with the time horizon H a parameter rather than the shorter fixed scale eH.
No straight paths or two-visit tests are needed here. -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical
open scoped ENNReal
open ChaosF S3 VisitTest

structure TubeGridOk (φ : ℝ → ℝ → Phase → Phase) (t₀ H : ℝ) (τ : VisitTest) : Prop where
  path : ∃ z : Phase, τ.path = fun u => ref φ t₀ u z
  slab : 0 ≤ τ.start ∧ τ.start + τ.len ≤ 3*H
  Bpos : 0 < τ.B
  Upos : 0 < τ.U
  mesh : τ.B / τ.U ≤ τ.len

noncomputable def s9TubeGrid (φ : ℝ → ℝ → Phase → Phase) (t₀ H : ℝ) (N m : ℕ) : Finset VisitTest :=
  ((vc_P (vc_eps N m) (3*H) (vc_nn N m)).image fun p =>
    vc_testA φ t₀ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).filter (TubeGridOk φ t₀ H)

lemma s9TubeGrid_card (φ : ℝ → ℝ → Phase → Phase) (t₀ H : ℝ) (N m : ℕ) (hN : 2 ≤ N) :
    Fintype.card (↥(s9TubeGrid φ t₀ H N m)) ≤ (2*N)^(81*m+163) := by
  let G := s9TubeGrid φ t₀ H N m
  have hc : G.card ≤ (2*(2*vc_nn N m+2)^10) := by
    unfold G s9TubeGrid
    refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    have h := vc_P_card (vc_eps N m) (3*H) (vc_nn N m)
    refine h.trans ?_
    have h' : (2*vc_nn N m+1)^3 ≤ (2*vc_nn N m+2)^3 := Nat.pow_le_pow_left (by omega) _
    calc
      _ ≤ ((2*vc_nn N m+2)^3)^2*(2*vc_nn N m+2)^4 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h' 2)
      _ ≤ _ := by rw [show ((2*vc_nn N m+2)^3)^2*(2*vc_nn N m+2)^4=(2*vc_nn N m+2)^10 by ring]; omega
  have h := vc_index_card N m hN G hc
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at h
  simpa only [Fintype.card_coe] using (le_trans (Nat.le_add_right G.card _) h)

lemma tube_disc_ref {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T)
    {N m : ℕ} (hN : 2 ≤ N) {H K : ℝ} (hK : 0 < K)
    (hH1 : 3 * H ≤ 1) (hHpad : 3 * H < pad) (hHg : max 1 Cf * (3 * H) ≤ 1 / 21)
    (hH0 : 0 ≤ H)
    (τ : VisitTest) (z0 : Phase) (hz0 : ‖z0‖ ≤ (N : ℝ) ^ m)
    (hpath : τ.path = fun u => ref φ t₀ u z0) (hτ : TubeGridOk φ t₀ H τ)
    (hBbounds : ((N:ℝ)^m)⁻¹ ≤ τ.B ∧ τ.B ≤ (N:ℝ)^m)
    (hUbounds : ((N:ℝ)^m)⁻¹ ≤ τ.U ∧ τ.U ≤ (N:ℝ)^m) :
    ∃ σ ∈ s9TubeGrid φ t₀ H N m,
      (∀ u z, τ.Hit φ t₀ K u z → σ.Hit φ t₀ (K + 1) u z) ∧
      τ.len ≤ σ.len ∧ σ.len ≤ 2 * τ.len ∧ τ.B ≤ σ.B ∧ σ.B ≤ 2 * τ.B ∧ τ.U ≤ σ.U ∧ σ.U ≤ 2 * τ.U := by
  have hpad : 0 < pad := hf.pad_pos
  obtain ⟨hs0, hst⟩ := hτ.slab
  have hmesh := hτ.mesh
  obtain ⟨hBl, hBu⟩ := hBbounds
  obtain ⟨hUl, hUu⟩ := hUbounds
  have hX1 : (1 : ℝ) ≤ (N : ℝ) ^ m := one_le_pow₀ (by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
                                                      linarith)
  have hXpos : (0 : ℝ) < (N : ℝ) ^ m := by linarith
  have hXne : ((N : ℝ) ^ m) ≠ 0 := ne_of_gt hXpos
  have hBpos : 0 < τ.B := lt_of_lt_of_le (inv_pos.2 hXpos) hBl
  have hUpos : 0 < τ.U := lt_of_lt_of_le (inv_pos.2 hXpos) hUl
  have hlen : 0 ≤ τ.len := le_trans (div_pos hBpos hUpos).le hmesh
  have hsucc : (N : ℝ) ^ m + 1 ≤ (N : ℝ) ^ (m + 1) := (vc_pow_facts hN m).2.1
  have hRm : (N : ℝ) ^ m ≤ (N : ℝ) ^ (m + 2) := by linarith [(vc_pow_facts hN m).2.2]
  obtain ⟨g, hg, hgd, hgn⟩ := vc_approx_phase (R := (N : ℝ) ^ (m + 2)) (vc_eps_pos hN m) (z := z0)
    (le_trans hz0 hRm)
  obtain ⟨s', e', B', U', hs'm, he'm, hB'm, hU'm, hs'0, hs'le, hee, he'top, hlen2, hlen3, hB1, hB2, hU1, hU2⟩ :=
    vc_grid_params hN τ.start τ.len τ.B τ.U (3 * H) hs0 hst hH1 hlen hBl hBu hUl hUu
  have hεpos : 0 < vc_eps N m := vc_eps_pos hN m
  obtain ⟨h3, h5, h2⟩ := vc_eps_facts hN m
  rw [one_div] at h3 h5
  have hXinvpos : (0 : ℝ) < ((N : ℝ) ^ m)⁻¹ := inv_pos.2 hXpos
  have hsq : ((N : ℝ) ^ m) ^ 2 * ((N : ℝ) ^ m)⁻¹ = (N : ℝ) ^ m := by
    rw [sq, mul_assoc, mul_inv_cancel₀ hXne, mul_one]
  have hXX : (N : ℝ) ^ m ≤ ((N : ℝ) ^ m) ^ 2 * τ.B := by
    have := mul_le_mul_of_nonneg_left hBl (sq_nonneg ((N : ℝ) ^ m))
    rw [hsq] at this; linarith
  have hX2B : 0 ≤ ((N : ℝ) ^ m) ^ 2 * τ.B := by positivity
  have hratio : 3 * τ.U ≤ 4 * ((N : ℝ) ^ m) ^ 2 * τ.B := by linarith
  have hXinv1 : ((N : ℝ) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hX1
  have hε1 : vc_eps N m ≤ 1 := by linarith
  have h5' : 5 * ((N : ℝ) ^ m) ^ 2 * vc_eps N m ≤ 1 := by linarith
  have hU2e' : 2 * vc_eps N m ≤ τ.U := by linarith
  have hB'pos : 0 < B' := by linarith
  have hU'pos : 0 < U' := by linarith
  have hEE : s' + (e' - s') = e' := by ring
  have hOk : TubeGridOk φ t₀ H (vc_testA φ t₀ g s' e' B' U') := by
    refine ⟨⟨g, rfl⟩, ⟨hs'0, ?_⟩, hB'pos, hU'pos, ?_⟩
    · show s' + (e' - s') ≤ 3 * H
      rw [hEE]; exact he'top
    · show B' / U' ≤ e' - s'
      have key : B' * τ.U ≤ τ.B * U' := by
        have ha : B' * τ.U ≤ (τ.B + 3 * vc_eps N m) * τ.U := mul_le_mul_of_nonneg_right hB2 hUpos.le
        have hb1 : τ.B * (τ.U + 4 * ((N : ℝ) ^ m) ^ 2 * vc_eps N m) ≤ τ.B * U' :=
          mul_le_mul_of_nonneg_left hU1 hBpos.le
        have hb2 : vc_eps N m * (3 * τ.U) ≤ vc_eps N m * (4 * ((N : ℝ) ^ m) ^ 2 * τ.B) :=
          mul_le_mul_of_nonneg_left hratio hεpos.le
        linarith
      have hmesh' : B' / U' ≤ τ.B / τ.U := by
        rw [div_le_div_iff₀ hU'pos hUpos]; linarith
      exact le_trans (le_trans hmesh' hmesh) hlen3
  have hP : (g, s', e', B', U') ∈ vc_P (vc_eps N m) (3 * H) (vc_nn N m) :=
    vc_mem_P hg hs'm he'm hB'm hU'm
  refine ⟨vc_testA φ t₀ g s' e' B' U', Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(g,s',e',B',U'),hP,rfl⟩,hOk⟩, ?_, ?_⟩
  · intro u z hHit
    have hH := hHit
    unfold VisitTest.Hit at hH
    obtain ⟨hu, hpos, hvel⟩ := hH
    rw [hpath] at hpos hvel
    dsimp only at hpos hvel
    have hu0 : u ∈ Icc (0 : ℝ) (3 * H) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hclose := vc_ref_close T pad Cf cf f hf φ hφ t₀ (H) (vc_t0_win hf.pad_pos ht) hH0
      (fun v hv => vc_win hf.pad_pos ht hH0 hHpad v hv) hHg g z0 (vc_eps N m)
      (by rw [norm_sub_rev]; exact hgd) u hu0
    have hfst : ‖(ref φ t₀ u g).1 - (ref φ t₀ u z0).1‖ ≤ 2 * vc_eps N m := by
      have := norm_fst_le (ref φ t₀ u g - ref φ t₀ u z0)
      rw [Prod.fst_sub] at this; linarith
    have hsnd : ‖(ref φ t₀ u g).2 - (ref φ t₀ u z0).2‖ ≤ 2 * vc_eps N m := by
      have := norm_snd_le (ref φ t₀ u g - ref φ t₀ u z0)
      rw [Prod.snd_sub] at this; linarith
    show u ∈ Set.Icc s' (s' + (e' - s')) ∧ ‖(ref φ t₀ u g).1 - (ref φ t₀ u z).1‖ ≤ B' ∧
      ‖(ref φ t₀ u g).2 - (ref φ t₀ u z).2‖ ≤ (K + 1) * U'
    rw [hEE]
    refine ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_, ?_⟩
    · have e1 : (ref φ t₀ u g).1 - (ref φ t₀ u z).1
          = ((ref φ t₀ u g).1 - (ref φ t₀ u z0).1) + ((ref φ t₀ u z0).1 - (ref φ t₀ u z).1) := by abel
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      linarith
    · have e1 : (ref φ t₀ u g).2 - (ref φ t₀ u z).2
          = ((ref φ t₀ u g).2 - (ref φ t₀ u z0).2) + ((ref φ t₀ u z0).2 - (ref φ t₀ u z).2) := by abel
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      have hUU' : (K + 1) * τ.U ≤ (K + 1) * U' := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
  · have hX2e : 2 * vc_eps N m ≤ ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ := by
      have hid : 2 * vc_eps N m = ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ * (2 * ((N : ℝ) ^ m) ^ 2 * vc_eps N m) := by
        field_simp
      rw [hid]
      have hnn : 0 ≤ ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ := by positivity
      have := mul_le_mul_of_nonneg_left h2 hnn
      linarith
    have hBU2 : ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ ≤ τ.B / τ.U := by
      rw [le_div_iff₀ hUpos]
      have h1 : ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ * τ.U ≤ ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ * (N : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left hUu (by positivity)
      have h2 : ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ * (N : ℝ) ^ m = ((N : ℝ) ^ m)⁻¹ := by
        field_simp
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show τ.len ≤ e' - s'
      exact hlen3
    · show e' - s' ≤ 2 * τ.len
      linarith
    · show τ.B ≤ B'
      linarith
    · show B' ≤ 2 * τ.B
      linarith
    · show τ.U ≤ U'
      linarith
    · show U' ≤ 2 * τ.U
      linarith

end ChaosF.Proofs
