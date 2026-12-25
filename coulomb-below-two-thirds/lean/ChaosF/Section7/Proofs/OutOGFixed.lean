module

public import ChaosF.Section7.Proofs.OutOGuard
public import ChaosF.Section7.Proofs.ArrExtSelect
public import ChaosF.Section7.Proofs.TasmScale

/-! # Conditioning the repeated price on the third label -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical MeasureTheory
open scoped ENNReal

def out_o_GFixed {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (H : out_o_H)
    (κ C X s : ℝ) (K : Finset (Fin N)) (Z : Config N) (D : Finset (Fin N)) : Prop :=
  ∃ g : (Fin 2 → Phase) → ℝ,
    arr_ExtTest F L b Z K D κ C g ((N:ℝ)^2*(X*(scTau N^3*scRf N^2*s))) ∧
    (∀ w, g w ≤ (N:ℝ)^6) ∧
    ∀ w, (∑ k ∈ K \ D, out_o_floor N H (Z k) w) ≤ g w

theorem out_o_gfixed (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 0 < κ) (ha : 0 < a) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ m n : ℕ,
      ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool), n ≤ N →
      F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ R, L.Ok F R) →
      ∀ (K : Finset (Fin N)) (H : out_o_H) (s X : ℝ), Measurable (Function.uncurry H) →
      0 < s → 0 < X →
      (∫⁻ z, out_o_P F L b H z ∂RepulsiveChaos.markLaw F.E.f (L.I.from' b)) ≤
        ENNReal.ofReal (charge N*(X*(scTau N^3*scRf N^2*s))) →
      ∃ G : Set (Config N),
        SampleGood a 1 (productLaw F.E.f (L.I.from' b) N) G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card:ℝ) ≤ (C*logScale N^m+D)*likelihoodScale N ∧
          out_o_GFixed F L b H κ (C*logScale N^m) (D*X) s K Z O := by
  obtain ⟨C,hC,m,n,ht⟩ := out_o_test P hP Bs T pad Cf cf κ (a+1) hκ (by linarith)
  obtain ⟨D,hD,hsel⟩ := arr_ext_select (a+1) (by linarith)
  obtain ⟨_,_,hμ⟩ := arr_probe_density P Bs T pad Cf cf
  refine ⟨C,D,hC,hD,m,n+3,?_⟩
  intro F N L b hn h ho K H s X hh hs hx hmean
  let μ := RepulsiveChaos.markLaw F.E.f (L.I.from' b)
  let ν := productLaw F.E.f (L.I.from' b) N
  letI : IsProbabilityMeasure μ := (hμ F N _ h).2.2.2
  have hp := (tut_log_le_p N (by omega)).2
  let M := X*(scTau N^3*scRf N^2*s)
  have hM : 0 < M := by
    have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    unfold M scTau scRf powScale
    positivity
  have hPm : Measurable (out_o_P F L b H) := hh.lintegral_prod_right'
  obtain ⟨G,hG,hg⟩ := hsel N h.two μ ∅ K (by simp) (fun _ => out_o_P F L b H) M hM
    (hPm.comp measurable_snd) (fun _ _ _ => rfl)
  let U := D*M
  have hu : 0 < U := mul_pos hD hM
  obtain ⟨V,hV,hv⟩ := ht F N L b (by omega) h ho K _ _ _
    (out_o_guard_bound F L b H K M U hh hu.le) (out_o_guard_shift F L b H K M U)
  refine ⟨_,tasm_sampleGood_inter a hp ν V G hV hG,?_⟩
  intro Z hZ
  obtain ⟨O,hO,hc⟩ := hv Z hZ.1
  obtain ⟨hcard,htot⟩ := hg Z hZ.2 hmean
  let S := out_o_keep F L b H K M Z
  have hguard : (∑ k ∈ S, out_o_P F L b H (Z k)) ≤ ENNReal.ofReal U := htot
  refine ⟨O ∪ (K \ S),?_,out_o_guard F L b H K M U (out_o_floor N H) Z,?_,?_,?_⟩
  · rw [add_mul]
    exact (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans
      (by rw [Nat.cast_add]; exact add_le_add hO hcard)
  · rw [mul_assoc D]
    intro z hz W hw
    exact hc z hz W (fun e he i => ⟨fun hi => (hw e he i).1 (Finset.mem_union_left _ hi),
      (hw e he i).2⟩)
  · intro w
    simp only [out_o_guard,show out_o_keep F L b H K M Z = S from rfl,ite_eq_left hguard]
    exact out_o_floor_cap N H Z S w
  intro w
  simp only [out_o_guard,show out_o_keep F L b H K M Z = S from rfl,ite_eq_left hguard]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨hk,hk'⟩ := Finset.mem_sdiff.mp hk
    exact by_contra fun hn => hk' (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hk,hn⟩))
  · exact fun k _ _ => ENNReal.toReal_nonneg

end ChaosF.Proofs
