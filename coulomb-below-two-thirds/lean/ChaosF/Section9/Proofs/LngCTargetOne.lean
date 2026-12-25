module

public import ChaosF.Section9.Proofs.LngCTargetList
public import ChaosF.Section9.Proofs.LngCTargetMesh
public import ChaosF.Section9.Proofs.LngCTargetSampleCost

/-! # One speed of the final catalogue with explicit losses (L10640–10680) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest sc)
open S9 Set

structure lngC_Catalogue {N : ℕ} (P : Pm) (D : Block N) (D' z U x : ℝ)
    (L : Finset VisitTest) : Prop where
  card : (L.card : ℝ) ≤ sc (P.κ / 100) N * (D.k * (charge N / D.ε) * sc lngC_M N / D')
  tests : ∀ τ ∈ L, LOk P D τ ∧ τ.len = lngC_slabLen N z U ∧
    τ.U = sc (P.κ / 400) N * U ∧
    τ.B = sc (P.κ / 400) N * max (lngC_width N z U) (sc (xT + x) N)

theorem lngC_target_one :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (D : Block N) (H : Entries N) (P Q : Pm)
      (m : ℕ) (t z U x D' R : ℝ) (s : Fin N → ℝ),
      BetaRange D.β → likelihoodScale N ≤ D.k → 0 < D' → D' ≤ sc xD N →
      0 < P.κ ∧ P.κ ≤ 1 / 1000000000 → m ≤ P.m → 7 ≤ P.m →
      Q.Lv N = sc (P.κ / 1000) N → Q.Lv N + max R 1 ≤ sc (P.κ / 400) N →
      (C+1) * (logScale N+1) ≤ sc (P.κ / 1000) N →
      x ∈ Icc xe xf → 0 < z → sc xT N ≤ U → U ≤ (N : ℝ) ^ (5 : ℝ) →
      sc z N / min 1 U = sc lngC_M N →
      lngC_slabLen N z U * U = sc (xT - lngC_M) N →
      lngC_Tubes Q m D H t z U → (∀ i, 0 ≤ s i) →
      (∀ i, ∀ u ∈ Icc 0 t, u ≤ entry D H i → ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ U) →
      ∃ L : Finset VisitTest, lngC_Catalogue P D D' z U x L ∧
        ∀ i, lngC_Portion D H t R (D' / sc (P.κ/1000) N) U x (s i) i →
          ∃ τ ∈ L, ∃ u ∈ Icc (s i) t, Hits P D τ u i := by
  obtain ⟨C, hC, hs⟩ := lngC_target_resize
  refine ⟨C, hC, ?_⟩
  intro N hN D H P Q m t z U x D' R s hβ hk hD' hle hκ hm hm' hQ hbig hlog hx hz hU htop hscale hlen hlist hstart hvel
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp (y : ℝ) : 0 < sc y N := Real.rpow_pos_of_pos (zero_lt_one.trans_le hn) _
  have hU' := (hp _).trans_le hU
  let K := sc (P.κ / 400) N
  have hK : 0 < K := hp _
  have hQ' : 0 < Q.Lv N := hQ.symm ▸ hp _
  have hP : 1 ≤ P.Lv N := Real.one_le_rpow hn (by linarith [hκ.1])
  obtain ⟨hV,hL,hB,hpoly⟩ := lngC_target_mesh (v := P.κ / 400) hN hz hU' hlen hU hx
    ⟨by linarith [hκ.1], by linarith [hκ.2]⟩ htop P.m hm'
  have hspeed : Q.Lv N * U + U ≤ P.Lv N * (K * U) := by
    have hsum : Q.Lv N + 1 ≤ K := le_trans (by gcongr; exact le_max_right _ _) hbig
    rw [← add_one_mul]
    exact (mul_le_mul_of_nonneg_right hsum hU'.le).trans (le_mul_of_one_le_left hV.le hP)
  let W := max (lngC_width N z U) (sc (xT+x) N)
  have hsize : Q.Lv N * lngC_width N z U + R * sc (xT+x) N ≤ K * W := by
    have hW : 0 < W := (hp _).trans_le (le_max_right _ _)
    calc
      _ ≤ Q.Lv N * W + max R 1 * W :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hQ'.le)
          (mul_le_mul (le_max_left _ _) (le_max_right _ _) (hp _).le
            (zero_le_one.trans (le_max_right _ _)))
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hbig hW.le
  obtain ⟨L, hc, ht, hh⟩ := hs N hN D H P Q m t z U x (K * U) (K * W)
    (D' / sc (P.κ/1000) N) R s hlist (div_pos hD' (hp _)) hm hV hL hB hpoly
    hspeed hsize hstart hvel
  refine ⟨L, ⟨?_, ht⟩, hh⟩
  rw [hQ, mul_div_assoc (D.k * _) (sc z N), hscale] at hc
  exact hc.trans (lngC_target_sample_cost hN D hβ hk hC hκ hD' hle hlog)

end ChaosF.Proofs
