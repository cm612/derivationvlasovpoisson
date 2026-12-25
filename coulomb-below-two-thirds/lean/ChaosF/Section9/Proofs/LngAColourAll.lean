module

public import ChaosF.Section9.Proofs.LngAColourBoth
public import ChaosF.Section9.Proofs.TubeCounts

/-! # Simultaneous plain and encounter-class tube counts -/

@[expose] public section

namespace ChaosF.Proofs

open Set Classical S3 S9
open RepulsiveChaos (productLaw)

lemma lngA_tube_mono {N : ℕ} (hN : 2 ≤ N) (P P' : Pm)
    (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O O' : Finset (Fin N))
    (Q : Fin N → Prop) (g : ℝ) (hg : 0 ≤ g) (hm : P'.m ≤ P.m) (hLc : P.Lc N ≤ P'.Lc N)
    (hO : O ⊆ O') (ht : TubeCounts P φ t₀ Z O Q g) : TubeCounts P' φ t₀ Z O' Q g := by
  intro z hz u l y U hu hul hy hb
  have hbase : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (N : ℝ) ^ P'.m ≤ (N : ℝ) ^ P.m := pow_le_pow_right₀ hbase hm
  have hmR : (P'.m : ℝ) ≤ P.m := by exact_mod_cast hm
  have hlow : (N : ℝ) ^ (-(P.m : ℝ)) ≤ (N : ℝ) ^ (-(P'.m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hbase (neg_le_neg hmR)
  have hb' : ∀ x ∈ ({l, y, U} : Set ℝ), (N : ℝ) ^ (-(P.m : ℝ)) ≤ x ∧
      x ≤ (N : ℝ) ^ P.m := fun x hx => ⟨hlow.trans (hb x hx).1, (hb x hx).2.trans hpow⟩
  have hl : 0 ≤ l := (by positivity : 0 ≤ (N : ℝ) ^ (-(P'.m : ℝ))).trans (hb l (by simp)).1
  have hU : 0 ≤ U := (by positivity : 0 ≤ (N : ℝ) ^ (-(P'.m : ℝ))).trans (hb U (by simp)).1
  have hcard :
      (tubeCount φ t₀ Z (live O' Q) (Icc u (u + l)) y U z).card ≤
        (tubeCount φ t₀ Z (live O Q) (Icc u (u + l)) y U z).card := by
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    intro i hi
    have h := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨h.1, fun hmem => h.2.1 (hO hmem), h.2.2⟩
  exact (Nat.cast_le.mpr hcard).trans
    ((ht z (hz.trans hpow) u l y U hu hul hy hb').trans
      (mul_le_mul_of_nonneg_right hLc (by positivity)))

lemma lngA_colour_all (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∃ mc : ℕ, ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ,
      ∀ f, ChaosData T pad Cf cf f → ∀ φ, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
          ∀ (P : Pm) (D : Block N), P.m = m → mc ≤ P.mc → C₀ ≤ P.C →
            D.φ = φ → D.t₀ = t₀ → D.γ 0 = Z → O ⊆ D.O → Closed D D.O →
            (∀ i, i ∉ D.O → (grp D i).card ≤ m₀) →
            TubeCounts P φ t₀ Z D.O (fun _ => True) 1 ∧
              TubeCounts P φ t₀ Z D.O (Sec D) (sc xrho N) ∧
              TubeCounts P φ t₀ Z D.O (Strong D) (sc (xrho + (xD - xf)) N) := by
  obtain ⟨Ca, hCa, mc, Np, hplain⟩ := tube_counts_proof T pad Cf cf (a+1) (by linarith) m
  obtain ⟨Cc, _, Nc, hcolour⟩ := lngA_colour_both T pad Cf cf (a+1) (by linarith) m₀ m
  refine ⟨Ca + (20*(a+1)+60), by linarith, max 4 mc, max 1 Cc,
    one_pos.trans_le (le_max_left _ _), max Np Nc, ?_⟩
  intro f hf φ hφ N hN₀ hN t₀ ht
  obtain ⟨Gp, hGp, hp⟩ := hplain f hf φ hφ N (by omega) hN t₀ ht
  obtain ⟨Gc, hGc, hc⟩ := hcolour f hf φ hφ N (by omega) hN t₀ ht
  refine ⟨Gp ∩ Gc, lngA_inter hN hGp hGc, ?_⟩
  intro Z hZ
  obtain ⟨Op, hOp, hpZ⟩ := hp Z hZ.1
  obtain ⟨Oc, hOc, hcZ⟩ := hc Z hZ.2
  refine ⟨Op ∪ Oc, ?_, ?_⟩
  · calc
      ((Op ∪ Oc).card : ℝ) ≤ (Op.card : ℝ) + Oc.card := by
        exact_mod_cast Finset.card_union_le Op Oc
      _ ≤ _ := by rw [add_mul]; exact add_le_add hOp hOc
  intro P D hPm hmc hC hφD htD hZD hO hclosed hsize
  have hPC : 1 ≤ P.C := (le_max_left _ _).trans hC
  let Pp : Pm := {P with mc := mc}
  have hLc : Pp.Lc N ≤ P.Lc N := by
    change P.C * logScale N ^ mc ≤ P.C * logScale N ^ P.mc
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (vc_L_ge_one hN) (by omega)) (zero_le_one.trans hPC)
  exact ⟨lngA_tube_mono hN Pp P φ t₀ Z Op D.O (fun _ => True) 1 zero_le_one
      le_rfl hLc (Finset.subset_union_left.trans hO) (hpZ Pp hPm rfl hPC),
    hcZ P D hPm (by omega) ((le_max_right _ _).trans hC) hφD htD hZD
      (Finset.subset_union_right.trans hO) hclosed hsize⟩

end ChaosF.Proofs
