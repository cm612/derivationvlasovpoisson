module

public import ChaosF.Section9.Proofs.LngCConclusionCore
public import ChaosF.Section9.Proofs.LngCConclusionStop
public import ChaosF.Section9.Proofs.LngCConclusionScales
public import ChaosF.Section9.Proofs.LngCConclusionDeferred
public import ChaosF.Section9.Proofs.LngBLongExterior
public import ChaosF.Section9.Proofs.LngAExtLengths

/-! # The stopping bounds and final exterior impulse on a long interval -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eH eW Block Entries VisitTest live)
open S9 Set Classical

private lemma lngC_conc_big {P : Pm} {m m' : ℕ} {κ κ' : ℝ} {Z Z' : Finset ℝ}
    (h : P.Big m κ Z) (hm : m' ≤ m) (hk : κ ≤ κ') (hz : Z' ⊆ Z) : P.Big m' κ' Z' :=
  ⟨hm.trans h.m, ⟨h.κ.1,h.κ.2.trans hk⟩, ⟨hz.trans h.𝒵.1,h.𝒵.2⟩, h.pos⟩

theorem lngC_long_conclusion
    (hInherited : ∀ (ζ : ℝ → ℝ) (_hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (_hr : r.Pos) (mf : ℕ) (c₁ : ℝ) (_hc₁ : 0 < c₁),
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs → ∃ c : ℝ, 0 < c ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
          Sparse.sparseSum D.ζ (par D) (before D H n) (entry D H) D.γ t (logScale N ^ mf * (par D).Rflat N) ≤ (N : ℝ) ^ (-c) * D.k ∧
          ((Finset.univ.filter fun j => Marked D H n t j ∧ j ∉ D.O).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧
          ((enteredBy D H (ByEncounter D H) n).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧
          (∀ V : ℝ, (N : ℝ) ^ c₁ * sc eW N ≤ V → V ≤ (N : ℝ) ^ (-c₁) → ∃ Q : Finset Pos, (Q.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧ (∀ q ∈ Q, ‖q‖ ≤ (N : ℝ) ^ m) ∧
            ∀ u ∈ Icc 0 t, ∀ i ∈ before D H n, entry D H i ≤ u →
              (∃ q ∈ Q, ‖(D.γ u i).2 - q‖ ≤ 100 * V) ∨ ∃ l ∈ before D H n, entry D H l ≤ u ∧ ‖(D.γ u i).2 - (D.γ 0 l).2‖ ≤ 100 * V) ∧
          ∃ Q : Finset Phase, (Q.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧ (∀ q ∈ Q, ‖q‖ ≤ (N : ℝ) ^ m) ∧ ∀ u ∈ Icc 0 t, ∀ i ∈ before D H n, entry D H i ≤ u →
            let z := Sparse.mark (sc xT N) 0 u (D.γ u i)
            (∃ q ∈ Q, ‖z - q‖ ≤ 300 * sc eW N) ∨ ∃ l ∈ before D H n, entry D H l ≤ u ∧ ‖z - Sparse.mark (sc xT N) 0 0 (D.γ 0 l)‖ ≤ 300 * sc eW N)
    (hPush : ∀ (ζ : ℝ → ℝ) (_hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (_hr : r.Pos),
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∀ Cs θ : ℝ, 0 < Cs → 0 < θ → ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
          ∃ (Ex : Finset (Fin N)) (Aux : Finset Pos) (lists : Finset (VisitTest × ℝ)), (Ex.card : ℝ) ≤ θ * D.k ∧ (Aux.card : ℝ) ≤ θ * D.k ∧ (∀ v ∈ Aux, ‖v‖ ≤ (N : ℝ) ^ P.m) ∧ ForestLists P D lists ∧
            ∀ i < H.len, i < n → ByTrigger D H i → grp D (H.rep i) ⊆ Ex ∨ ∃ j ∈ grp D (H.rep i), ∃ v, Qual P D lists j v ∧ (v ∈ Aux ∨ ∃ l ∈ before D H i, v = (D.γ 0 l).2))
    (hModerate : ∀ (ζ : ℝ → ℝ) (_hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (_hr : r.Pos),
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ δ : ℝ, 0 < δ ∧ ∀ Cs : ℝ, 0 < Cs → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t → ∀ D' ∈ Icc (sc (eH - δ) N) (sc xD N),
          ((live D.O fun i => D' ≤ imp D H t i).card : ℝ) ≤ C * (D.k * (sc xD N / D')))
    (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f → (D.O.card : ℝ) ≤ P.γ / 4 * D.k →
        ∀ H : Entries N, IsHistory D H → ((before D H H.len).card : ℝ) ≤ D.k ∧ extB D H D.tf + extU D H H.len D.tf ≤ C * (D.k * sc xT N) ∧
          deferred R E Z te D H D.tf ≤ (N : ℝ) ^ (-c) * (D.k * sc xT N) := by
  obtain ⟨m₁,κ₁,hκ₁,h₁⟩ := lngB_long_exterior ζ hζ T pad Cf cf r hr
  obtain ⟨m₂,κ₂,hκ₂,h₂⟩ := hInherited ζ hζ T pad Cf cf r hr 0 1 zero_lt_one
  obtain ⟨m₃,κ₃,hκ₃,Z₃,hZ₃,h₃⟩ := hPush ζ hζ T pad Cf cf r hr
  obtain ⟨m₄,κ₄,hκ₄,Z₄,hZ₄,h₄⟩ := hModerate ζ hζ T pad Cf cf r hr
  refine ⟨m₁ + m₂ + m₃ + m₄, min (min κ₁ κ₂) (min κ₃ κ₄),
    lt_min (lt_min hκ₁ hκ₂) (lt_min hκ₃ hκ₄), Z₃ ∪ Z₄, ?_, ?_⟩
  · intro x hx
    exact (Finset.mem_union.mp hx).elim (hZ₃ x) (hZ₄ x)
  intro P hp
  by_cases hT : 0 < T
  · have hγ := hp.pos.2.2.1
    have h12 := min_le_left (min κ₁ κ₂) (min κ₃ κ₄)
    have h34 := min_le_right (min κ₁ κ₂) (min κ₃ κ₄)
    obtain ⟨C,hC,hE⟩ := h₁ P (lngC_conc_big hp (by omega)
      (h12.trans (min_le_left _ _)) (Finset.empty_subset _))
    let Cs := C + 5
    have hCs : 0 < Cs := by unfold Cs; positivity
    obtain ⟨N₁,hE'⟩ := hE Cs hCs
    obtain ⟨a,ha,_,N₂,hI⟩ := h₂ P (lngC_conc_big hp (by omega)
      (h12.trans (min_le_right _ _)) (Finset.empty_subset _)) Cs hCs
    obtain ⟨N₃,hP⟩ := h₃ P (lngC_conc_big hp (by omega)
      (h34.trans (min_le_left _ _)) (Finset.subset_union_left)) Cs (P.γ / 8) hCs (by positivity)
    obtain ⟨δ,hδ,hM⟩ := h₄ P (lngC_conc_big hp (by omega)
      (h34.trans (min_le_right _ _)) (Finset.subset_union_right))
    obtain ⟨B,hB,N₄,hM'⟩ := hM Cs hCs
    obtain ⟨c,hc,N₅,hJ⟩ := lngC_conc_deferred r hr δ B hδ hB
    obtain ⟨N₆,hS⟩ := lngC_conc_scales P hγ a ha
    obtain ⟨N₇,hL⟩ := lngA_ext_lengths T hT
    refine ⟨Cs,c,hCs,hc,N₁ + N₂ + N₃ + N₄ + N₅ + N₆ + N₇,?_⟩
    intro E hz ht N hn hN R Z te g D ho hR hO H hh
    have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hn0 := zero_lt_one.trans_le hn1
    have hk : 0 < D.k := (show 0 < likelihoodScale N from Real.rpow_pos_of_pos hn0 _).trans_le hR.k_low
    have hkt : 0 < D.k * sc xT N := mul_pos hk (Real.rpow_pos_of_pos hn0 _)
    have hlow : scBigH N / 2 ≤ blockLen E.T N := by
      rw [ht]
      exact (hL N (by omega) hN).2.1
    obtain ⟨hm,hmark,henc⟩ := hS N (by omega) hN _ hR.k_low
    have hinit : (D.O.card : ℝ) ≤ D.k := hO.trans
      (mul_le_of_le_one_left hk.le (by linarith [hp.pos.2.2.2]))
    have hbound (n : ℕ) (t : ℝ) (hpref : Prefix D H Cs n t) :
        extB D H t + extU D H n t < Cs * (D.k * sc xT N) ∧
        deferred R E Z te D H t ≤ (N : ℝ) ^ (-c) * (D.k * sc xT N) := by
      have hmod := hM' E hz ht N (by omega) hN R Z te g D ho hR H hh n t hpref
      have hd := hJ N (by omega) hN T pad Cf cf P E R Z te g D ho hR hlow H hh t
        ⟨hpref.1.2.1,hpref.1.2.2.1⟩ hmod
      have hd' := hd.trans (mul_le_of_le_one_left hkt.le
        (Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr hc.le)))
      have he := (hE' E hz ht N (by omega) hN R Z te g D ho hR H hh n t hpref).1
      refine ⟨he.trans_lt ?_,hd⟩
      unfold Cs
      linarith
    have hfinal : Prefix D H Cs H.len D.tf := by
      refine lngC_conc_stop hN D hR.physical H hh P.m₀ hR.launch.size hm hinit Cs
        (mul_pos hCs hkt) ?_
      intro n t hpref
      obtain ⟨_,hm',he',_⟩ := hI E hz ht N (by omega) hN R Z te g D ho hR H hh n t hpref
      have hpush := hP E hz ht N (by omega) hN R Z te g D ho hR H hh n t hpref
      have hu : 0 ≤ extU D H n t := by
        refine intervalIntegral.integral_nonneg_of_forall hpref.1.2.1 fun u =>
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
        unfold Block.F Sparse.pairF charge
        positivity
      exact ⟨lngC_conc_core P D H hh hR.physical.omitted hR.launch.size hR.lists.forest
        hO hpref ((mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg _)).trans hmark)
        (he'.trans henc) hpush, (le_add_of_nonneg_right hu).trans_lt (hbound n t hpref).1⟩
    obtain ⟨he,hd⟩ := hbound H.len D.tf hfinal
    exact ⟨hfinal.2.1,he.le,hd⟩
  · refine ⟨1,1,zero_lt_one,zero_lt_one,0,?_⟩
    intro E _ ht N _ _ R Z te g D ho
    exact (hT (ht ▸ ho.good.data.T_pos)).elim

end ChaosF.Proofs
