module

public import ChaosF.Section3.Proofs.SparseL3

/-! # Part F, Section 3: the chain for `sk_L`, the `u ≤ V` part covered by the cells of size `V'` -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The integral over `[0, T]` of the cut-off `1(t < T')` of a nonnegative integrable function is at most
the integral over `[0, T']`. -/
lemma sk_ite_mono {tf T T' : ℝ} (h0 : 0 ≤ tf) (hT0 : 0 ≤ T) (hTf : T ≤ tf) (hT'0 : 0 ≤ T') (hT'f : T' ≤ tf)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 tf) (hgn : ∀ t, 0 ≤ g t) :
    ∫ t in (0 : ℝ)..T, (if t < T' then g t else 0) ≤ ∫ t in (0 : ℝ)..T', g t := by
  have hI := sd_ite_ii h0 hg (T := T')
  calc ∫ t in (0 : ℝ)..T, (if t < T' then g t else 0)
      ≤ ∫ t in (0 : ℝ)..tf, (if t < T' then g t else 0) :=
        intervalIntegral.integral_mono_interval le_rfl hT0 hTf
          (ae_of_all _ fun t => by
            show 0 ≤ (if t < T' then g t else 0)
            split_ifs
            · exact hgn t
            · exact le_refl _)
          hI
    _ = ∫ t in (0 : ℝ)..T', g t := sd_ite_int h0 hT'0 hT'f hg

/-- **Pointwise cover of the `u ≤ V` part.** For `t < T₁(V,c)`, the triple sum over the labels of `C_c` with
`u ≤ V` is at most the sum over the centres `c'` of size `V'` near `c` of the (cut) triple sums of the cells `c'`. -/
lemma sk_W_pt (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf V V' M : ℝ) (c₁ C₁ : ℝ) (m : ℕ) (hA : P.Admissible N c₁ C₁ m) (hN : 2 ≤ N)
    (hL : 3 ≤ logScale N ^ 2) (h0 : 0 ≤ tf) (htf : tf ≤ 2 * P.H) (hWr : 0 < P.Wr) (hH : 0 < P.H)
    (hR : 0 < P.R1 N) (hV : 0 < V) (hV' : 0 < V') (hVV' : 102 * logScale N ^ 2 * V ≤ 9 * V')
    (hVR : V' + 100 * logScale N ^ 2 * V ≤ 2 * P.R1 N)
    (hM : ∀ t ∈ Icc (0 : ℝ) tf, ∀ e ∈ A, ‖mark P.H 0 t (γ t e)‖ + 2 * P.R1 N ≤ M)
    (c : Phase) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < st_T1 P A entry γ tf V c) (htf' : t ∈ Icc (0 : ℝ) tf) :
    ∑ i ∈ near A P.H 0 t (bigRadius N V) c (γ t), ∑ j ∈ (near A P.H 0 t (bigRadius N V) c (γ t)).erase i,
      mu (‖(γ t i).1 - (γ t j).1‖ / P.ε) *
        ∑ l ∈ (A.erase i).filter (fun l => relSize P.H (γ t i) (γ t l) ≤ V), Sparse.pairF ζ P.ε (γ t) i l ≤
    ∑ c' ∈ (st_ctr V' M).filter (fun c' => ‖c - c'‖ ≤ V'),
      (if t < st_T1 P A entry γ tf V' c' then
        ∑ i ∈ near A P.H 0 t (10 * V') c' (γ t), ∑ j ∈ (near A P.H 0 t (10 * V') c' (γ t)).erase i,
          ∑ l ∈ (near A P.H 0 t (10 * V') c' (γ t)).erase i,
            mu (‖(γ t i).1 - (γ t j).1‖ / P.ε) * Sparse.pairF ζ P.ε (γ t) i l
      else 0) := by
  have hε : 0 < P.ε := hA.pos.2.2.1
  have hL2V : 0 ≤ logScale N ^ 2 * V := mul_nonneg (sq_nonneg _) hV.le
  have hLV1 : logScale N ^ 2 * V ≤ V' := by linarith
  have hLV2 : 3 * V' ≤ logScale N ^ 2 * V' := mul_le_mul_of_nonneg_right hL hV'.le
  have hLV : logScale N ^ 2 * V + V' / 1000 ≤ logScale N ^ 2 * V' := by linarith
  have hVL : V ≤ logScale N ^ 2 * V := by
    have := mul_le_mul_of_nonneg_right hL hV.le
    linarith
  have ht2 : t ≤ 2 * P.H := le_trans htf'.2 htf
  have hMnn : ∀ i j, 0 ≤ mu (‖(γ t i).1 - (γ t j).1‖ / P.ε) :=
    fun i j => sk_mu_nonneg (div_nonneg (norm_nonneg _) hε.le)
  have hFnn : ∀ i j, 0 ≤ Sparse.pairF ζ P.ε (γ t) i j := fun i j => sci_pair_nn (ζ := ζ) (ε := P.ε) (γ := γ) i j t
  rcases (near A P.H 0 t (bigRadius N V) c (γ t)).eq_empty_or_nonempty with hE | ⟨i₀, hi₀⟩
  · rw [hE, Finset.sum_empty]
    exact Finset.sum_nonneg fun c' _ => by
      by_cases h : t < st_T1 P A entry γ tf V' c'
      · simp only [h, if_true]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
          mul_nonneg (hMnn i j) (hFnn i l)
      · simp only [h, if_false, le_refl]
  obtain ⟨hi₀A, hi₀n⟩ := (sci_mem A P.H 0 t (bigRadius N V) c (γ t) i₀).1 hi₀
  unfold bigRadius at hi₀n
  obtain ⟨c', hlat, hcc'⟩ := sp_nearest hV' c
  have hcc'' : ‖c' - c‖ ≤ V' := by rw [norm_sub_rev]; exact hcc'
  have hmk := hM t htf' i₀ hi₀A
  have hc'M : ‖c'‖ ≤ M := by
    have h1 := norm_sub_norm_le c' (mark P.H 0 t (γ t i₀))
    have h2 := norm_sub_le_norm_sub_add_norm_sub c' c (mark P.H 0 t (γ t i₀))
    rw [norm_sub_rev c (mark P.H 0 t (γ t i₀))] at h2
    linarith
  have hmem : c' ∈ (st_ctr V' M).filter (fun c' => ‖c - c'‖ ≤ V') :=
    Finset.mem_filter.2 ⟨(st_mem hV' c').2 ⟨hlat, hc'M⟩, hcc'⟩
  have hT' : t < st_T1 P A entry γ tf V' c' :=
    sk_T1_mono P A entry γ tf V V' c c' c₁ C₁ m hA hN hL h0 htf hWr hH hR hLV hcc' ht0 ht
  -- the containments of the label sets
  have hsub : near A P.H 0 t (bigRadius N V) c (γ t) ⊆ near A P.H 0 t (10 * V') c' (γ t) := by
    intro i hi
    obtain ⟨hiA, hin⟩ := (sci_mem A P.H 0 t (bigRadius N V) c (γ t) i).1 hi
    unfold bigRadius at hin
    refine (sci_mem A P.H 0 t (10 * V') c' (γ t) i).2 ⟨hiA, ?_⟩
    have := norm_sub_le_norm_sub_add_norm_sub (mark P.H 0 t (γ t i)) c c'
    linarith
  have hB : ∀ i ∈ near A P.H 0 t (bigRadius N V) c (γ t),
      (A.erase i).filter (fun l => relSize P.H (γ t i) (γ t l) ≤ V) ⊆
        (near A P.H 0 t (10 * V') c' (γ t)).erase i := by
    intro i hi l hl
    obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
    have hli : l ≠ i := (Finset.mem_erase.1 hl1).1
    have hlA : l ∈ A := (Finset.mem_erase.1 hl1).2
    obtain ⟨hiA, hin⟩ := (sci_mem A P.H 0 t (bigRadius N V) c (γ t) i).1 hi
    unfold bigRadius at hin
    refine Finset.mem_erase.2 ⟨hli, (sci_mem A P.H 0 t (10 * V') c' (γ t) l).2 ⟨hlA, ?_⟩⟩
    have hmd := sk_mark_dist P.H t hH ht0 (by linarith [htf'.2, htf]) (γ t i) (γ t l)
    have hic := norm_sub_le_norm_sub_add_norm_sub (mark P.H 0 t (γ t i)) c c'
    have hlc := norm_sub_le_norm_sub_add_norm_sub (mark P.H 0 t (γ t l)) (mark P.H 0 t (γ t i)) c'
    rw [norm_sub_rev (mark P.H 0 t (γ t l)) (mark P.H 0 t (γ t i))] at hlc
    linarith
  have hnest := sk_nest (near A P.H 0 t (bigRadius N V) c (γ t)) (near A P.H 0 t (10 * V') c' (γ t))
    (fun i => (A.erase i).filter (fun l => relSize P.H (γ t i) (γ t l) ≤ V))
    (fun i j => mu (‖(γ t i).1 - (γ t j).1‖ / P.ε)) (fun i j => Sparse.pairF ζ P.ε (γ t) i j)
    hMnn hFnn hsub hB
  calc _ ≤ ∑ i ∈ near A P.H 0 t (10 * V') c' (γ t), ∑ j ∈ (near A P.H 0 t (10 * V') c' (γ t)).erase i,
          ∑ l ∈ (near A P.H 0 t (10 * V') c' (γ t)).erase i,
            mu (‖(γ t i).1 - (γ t j).1‖ / P.ε) * Sparse.pairF ζ P.ε (γ t) i l := hnest
    _ = (if t < st_T1 P A entry γ tf V' c' then
        ∑ i ∈ near A P.H 0 t (10 * V') c' (γ t), ∑ j ∈ (near A P.H 0 t (10 * V') c' (γ t)).erase i,
          ∑ l ∈ (near A P.H 0 t (10 * V') c' (γ t)).erase i,
            mu (‖(γ t i).1 - (γ t j).1‖ / P.ε) * Sparse.pairF ζ P.ε (γ t) i l
      else 0) := by rw [if_pos hT']
    _ ≤ _ := Finset.single_le_sum (f := fun c'' => if t < st_T1 P A entry γ tf V' c'' then
        ∑ i ∈ near A P.H 0 t (10 * V') c'' (γ t), ∑ j ∈ (near A P.H 0 t (10 * V') c'' (γ t)).erase i,
          ∑ l ∈ (near A P.H 0 t (10 * V') c'' (γ t)).erase i,
            mu (‖(γ t i).1 - (γ t j).1‖ / P.ε) * Sparse.pairF ζ P.ε (γ t) i l
      else 0) (fun c'' _ => by
        by_cases h : t < st_T1 P A entry γ tf V' c''
        · simp only [h, if_true]
          exact sk_Wf_nonneg ζ P.ε (γ t) (near A P.H 0 t (10 * V') c'' (γ t)) (fun _ => (0:ℝ)) t hε.le
        · simp only [h, if_false, le_refl]) hmem

end ChaosF.Proofs
