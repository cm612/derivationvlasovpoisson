module

public import ChaosF.Section7.Proofs.OutOGuard
public import ChaosF.Section7.Proofs.ArrExtSelect
public import ChaosF.Section7.Proofs.OutOHatFixed

/-! # Conditioning the repeated price on the third label -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical MeasureTheory
open scoped ENNReal

def out_o_hat_GFixed {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (H : out_o_H)
    (κ C X s : ℝ) (K : Finset (Fin N)) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (D : Finset (Fin N)) : Prop :=
  ∃ g : (Fin 2 → Phase) → ℝ,
    out_o_hat_Test F L b Z y K D κ C g ((N:ℝ)^2*(X*(scTau N^3*scRf N^2*s))) ∧
    (∀ w, g w ≤ (N:ℝ)^6) ∧
    ∀ w, (∑ k ∈ K \ D, out_o_floor N H (Z k) w) ≤ g w

theorem out_o_hat_gfixed (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ m n : ℕ,
      ∀ (F : Pred) (N : ℕ) (L : Restart N), n ≤ N →
      F.Setup (L.I.from' false) P Bs T pad Cf cf N → (∃ R, OutRestart P F L R) →
      ∀ (K : Finset (Fin N)) (H : out_o_H) (s X : ℝ), Measurable (Function.uncurry H) →
      0 < s → 0 < X →
      (∫⁻ z, out_o_P F L false H z ∂RepulsiveChaos.markLaw F.E.f (L.I.from' false)) ≤
        ENNReal.ofReal (charge N*(X*(scTau N^3*scRf N^2*s))) →
      F.OffGood N L.I.a a fun Zh ξ =>
        let Z := shift Zh ξ
        ∃ O : Finset (Fin N), (O.card:ℝ) ≤ (C*logScale N^m+D)*likelihoodScale N ∧
          out_o_hat_GFixed F L false H κ (C*logScale N^m) (D*X) s K Z (arr_hat_y F L χ Zh Z) O := by
  have hc := out_o_hat_class_of_mass P hP Bs T pad Cf cf κ χ hκ
    (out_o_hat_mass P hP Bs T pad Cf cf κ χ hχ hκ)
    (arr_hat_guarded P hP Bs T pad Cf cf κ χ hχ hκ)
  obtain ⟨C,hC,m,n,ht⟩ := out_o_hat_test P hP Bs T pad Cf cf κ (a+1) χ hc
    (zero_lt_one.trans_le hκ) (by linarith)
  obtain ⟨D,hD,hsel⟩ := arr_ext_select (2*(a+1)) (by linarith)
  obtain ⟨_,_,hμ⟩ := arr_probe_density P Bs T pad Cf cf
  refine ⟨C,D,hC,hD,m,n+3,?_⟩
  intro F N L hn h ho K H s X hh hs hx hmean
  let μ := RepulsiveChaos.markLaw F.E.f (L.I.from' false)
  let : IsProbabilityMeasure μ := (hμ F N _ h).2.2.2
  have hp := (tut_log_le_p N (by omega)).2
  let M := X*(scTau N^3*scRf N^2*s)
  have hM : 0 < M := by
    have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    unfold M scTau scRf powScale
    positivity
  have hPm : Measurable (out_o_P F L false H) := hh.lintegral_prod_right'
  obtain ⟨G,hG,hg⟩ := hsel N h.two μ ∅ K (by simp) (fun _ => out_o_P F L false H) M hM
    (hPm.comp measurable_snd) (fun _ _ _ => rfl)
  let U := D*M
  have hu : 0 < U := mul_pos hD hM
  have hv := ht F N L (by omega) h ho K _ _ _
    (out_o_guard_bound F L false H K M U hh hu.le) (out_o_guard_shift F L false H K M U)
  refine arr_hat_mono (arr_hat_inter hp hv (arr_hat_lift (a:=a+1) hP h hG)) ?_
  intro Zh ξ hZ
  let Z := shift Zh ξ
  obtain ⟨O,hO,hc⟩ := hZ.1
  obtain ⟨hcard,htot⟩ := hg Z hZ.2 hmean
  let S := out_o_keep F L false H K M Z
  have hguard : (∑ k ∈ S, out_o_P F L false H (Z k)) ≤ ENNReal.ofReal U := htot
  refine ⟨O ∪ (K \ S),?_,out_o_guard F L false H K M U (out_o_floor N H) Z,?_,?_,?_⟩
  · rw [add_mul]
    exact (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans
      (by rw [Nat.cast_add]; exact add_le_add hO hcard)
  · rw [mul_assoc D]
    intro z hz W hw
    exact hc z hz W (fun e he i => ⟨fun hi => (hw e he i).1 (Finset.mem_union_left _ hi),
      (hw e he i).2⟩)
  · intro w
    simp only [out_o_guard,show out_o_keep F L false H K M Z = S from rfl,ite_eq_left hguard]
    exact out_o_floor_cap N H Z S w
  intro w
  simp only [out_o_guard,show out_o_keep F L false H K M Z = S from rfl,ite_eq_left hguard]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨hk,hk'⟩ := Finset.mem_sdiff.mp hk
    exact by_contra fun hn => hk' (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hk,hn⟩))
  · exact fun k _ _ => ENNReal.toReal_nonneg

end ChaosF.Proofs
