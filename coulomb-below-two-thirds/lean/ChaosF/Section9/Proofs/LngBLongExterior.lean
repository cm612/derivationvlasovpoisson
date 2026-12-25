module

public import ChaosF.Section9.Proofs.LngAExtLengths
public import ChaosF.Section9.Proofs.LngAExtIntegral
public import ChaosF.Section9.Proofs.LngAExtTailSum
public import ChaosF.Section9.Proofs.LngAExtTrack
public import ChaosF.Section9.Proofs.LngBExtBefore
public import ChaosF.Section9.Proofs.LngBExtSpend

/-! # The two exterior comparisons on every prefix -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc Block Entries)
open S9 Set

lemma lngB_ext_finish (B U J K A M : ℝ) (hb : 0 ≤ B) (hj : 0 ≤ J) (hk : 0 ≤ K)
    (ha : 0 ≤ A) (hm : 0 ≤ M) (hu : U ≤ B + A * K) (h : B ≤ J + M * K + A * K) :
    B + U ≤ (2 * M + 3 * A) * K + 4 * J ∧ U ≤ 2 * B + (2 * M + 3 * A) * K := by
  constructor <;> linarith [mul_nonneg ha hk, mul_nonneg hm hk]

theorem lngB_long_exterior (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ Cs : ℝ, 0 < Cs → ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
          extB D H t + extU D H n t ≤ C₁ * (D.k * sc xT N) + 4 * deferred R E Z te D H t ∧ extU D H n t ≤ 2 * extB D H t + C₁ * (D.k * sc xT N) := by
  obtain ⟨m,κ,hκ,htrack⟩ := lngA_ext_track ζ hζ T pad Cf cf
  refine ⟨m,κ,hκ,?_⟩
  intro P hP
  let A := 4 + 10 * r.CR
  let M := 24 * r.C * r.CR + 8
  have hr' : 0 < r.CR := lt_of_lt_of_le zero_lt_one hr.1
  have hc' := hr.2.2.1
  have hA : 0 < A := by unfold A; positivity
  have hM : 0 < M := by unfold M; positivity
  refine ⟨2 * M + 3 * A, by positivity,?_⟩
  intro Cs _
  by_cases hpos : 0 < T ∧ 0 < pad ∧ 0 < Cf
  case neg =>
    refine ⟨0,?_⟩
    intro E _ _ N _ _ R Z te g D _ hR
    exact (hpos ⟨hR.data.T_pos,hR.data.pad_pos,hR.data.C_pos⟩).elim
  obtain ⟨Nl,hl⟩ := lngA_ext_lengths T hpos.1
  obtain ⟨Nd,hd⟩ := htrack P hP
  obtain ⟨Ns,hs⟩ := lngB_ext_spend T pad Cf cf hpos.2.1 hpos.2.2 r hr
  obtain ⟨Nu,hu⟩ := lngB_ext_before T pad Cf cf r hr P hP.pos.1 hP.pos.2.1
  obtain ⟨Na,ha⟩ := lngA_ext_tail_sum T pad Cf cf r hr P hP.pos.1 hP.pos.2.1
  refine ⟨max (max Nl Nd) (max Ns (max Nu Na)),?_⟩
  intro E he hT N hn hN R Z te g D hov hR H hh n t hpre
  subst T
  obtain ⟨ht,hk,_⟩ := hpre
  obtain ⟨hsmall,hbig,hblock⟩ := hl N (by omega) hN
  have hcut : D.ζ = ζ := by rw [hov.eq]; exact he
  have hdev := hd E.f N (by omega) hN D hcut hR H hh n t ht
  have hbefore := hu N (by omega) hN E R Z te g D hov hR hov.good.cut hsmall hblock H hh n t ht hk hdev
  have htail := ha N (by omega) hN E R Z te g D hov hR hov.good.cut hsmall hblock H hh n t ht hk hdev
  obtain ⟨hi,hspend⟩ := hs N (by omega) hN E R Z te g D rfl hov hR.k_low hbig hblock
    t ⟨ht.2.1,ht.2.2.1⟩ (before D H n) hk
  have hcur := lngA_ext_integral hN D hR.physical H hh E R Z te g hov.eq ht hi
  have hK : 0 ≤ D.k * sc xT N :=
    mul_nonneg ((Nat.cast_nonneg _).trans hk) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hnF (u : ℝ) (i j : Fin N) : 0 ≤ D.F u i j := by
    unfold Block.F Sparse.pairF charge
    positivity
  refine lngB_ext_finish _ _ _ _ A M ?_ ?_ hK hA.le hM.le hbefore
    (hcur.trans (add_le_add (add_le_add le_rfl hspend) htail))
  all_goals
    exact intervalIntegral.integral_nonneg_of_forall ht.2.1 fun u =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnF u i j

end ChaosF.Proofs
