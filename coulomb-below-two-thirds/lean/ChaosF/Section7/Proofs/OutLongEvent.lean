module

public import ChaosF.Section7.Proofs.OutLongFinish
public import ChaosF.Section7.Proofs.OutLongGrid
public import ChaosF.Section7.Proofs.OutAllowance
public import ChaosF.Section4.Proofs.ContactSpeedGrid

/-! # A common tested event for auxiliary and outer steps -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical S7

def out_LongProduct (χ : ℝ → ℝ) (T pad Cf cf : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ B : ℝ, 0<B ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T=T →
    ∀ N ≥ N₀, 2≤N → ∀ I : Step N, (I.h=sch1 N ∨ I.h=scHm N) → I.d=scd1 N → I.InTime T →
    ∀ b, ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' b) N) G ∧
      ∀ z ∈ G, out_LongData I E χ b z B (B*logScale N^m)

theorem out_long_event (hcontacts : out_Input_long_contacts) (hpair : out_Input_small_pair_exterior)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos)
    (hprod : out_LongProduct χ T pad Cf cf) (c B : ℝ) (hc : 0 < c) (hB : 0 < B) (m : ℕ) :
    ∃ c' C : ℝ, 0 < c' ∧ 0 < C ∧ ∃ k m₁ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T=T →
      ∀ N ≥ N₀, 2 ≤ N → Tested (N := N) E a mt fun Z te =>
      ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ jo J I, IsLong R E Z te J jo I →
        I.InTime T ∧ likelihoodScale N * (I.h / scH N) ≤ I.P ∧
        (Inherited E Z I (outU R E Z te jo) c (B*logScale N^m) →
          Inherited E Z I (outU R E Z te jo) c' (C*logScale N^k) ∧
          ∃ S₁ S₀, LongLists I E χ Z c' (C*logScale N^k) m₁ S₁ S₀) := by
  obtain ⟨A,hA,l,m₁,t₁,n₁,hcon⟩ := hcontacts T pad Cf cf (a+2) (by linarith) r hr B c hc m
  obtain ⟨D,hD,j,t₂,n₂,hallow⟩ := out_long_allowance_of ws_signed_all T pad Cf cf (a+2) (by linarith) r hr
  obtain ⟨F,hF,n₃,hfast⟩ := contact_speed_grid_tests T pad Cf cf (a+2) (by linarith)
  obtain ⟨B',hB',m',hprod'⟩ := hprod (a+2+1) (by linarith)
  obtain ⟨t₄,n₄,hgrid⟩ := out_long_grid χ T pad Cf cf (a+2) B' (by linarith) m' hprod'
  let W := 1+B+A+D+F+B'
  let w := m+l+j+m'
  have hW1 : 1 ≤ W := by unfold W; linarith
  have hW := zero_lt_one.trans_le hW1
  obtain ⟨V,hV,v,n₅,hwv,hsel⟩ := out_long_select χ hχ T pad Cf cf c W B' w m' m₁ hc hW
    (by unfold W; linarith) (by unfold w; omega)
  obtain ⟨C,hC,k,n₆,hvk,hfinish⟩ := out_long_finish hpair χ hχ T pad Cf cf c V hc (hW1.trans hV) v m₁
  refine ⟨min (c/2) eta,C,lt_min (by positivity) (by norm_num [eta]),hW.trans_le (hV.trans hC),
    k,m₁,max (max t₁ t₂ + 1) (max 12 t₄ + 1) + 1,n₁+n₂+n₃+n₄+n₅+n₆,?_⟩
  intro E hE he N hn hN
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp1 : 1 ≤ likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  have hleft := tested_and_proof hN (a:=a+1) (a':=a+2) (by linarith)
    (hcon E hE he N (by omega) hN) (hallow E hE he N (by omega) hN) hp1
  have hright := tested_and_proof hN (a:=a+1) (a':=a+2) (by linarith)
    (hfast E hE he N (by omega) hN) (hgrid E hE he N (by omega) hN) hp1
  obtain ⟨𝒯,G,hcard,hgood,hQ⟩ := tested_and_proof hN (a:=a) le_rfl hleft hright hp1
  refine ⟨𝒯,G,hcard,hgood,?_⟩
  intro te hte Z hZ hpass R hR jo J I hI
  obtain ⟨⟨hco,hal⟩,hspeed,hdata⟩ := hQ te hte Z hZ hpass
  obtain ⟨ht,hp,hup⟩ := hal R hR jo J I hI
  refine ⟨ht,hp,?_⟩
  intro hi
  obtain ⟨S,hS⟩ := hco R hR jo J I hI hi
  have hlong : (I.h = sch1 N ∨ I.h = scHm N) ∧ I.d = scd1 N ∧ I.b ≤ te := by
    cases hI with
    | outer _ => exact ⟨Or.inl rfl,rfl,min_le_right _ _⟩
    | aux _ _ _ => exact ⟨Or.inr rfl,rfl,(min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨hscale,hd,hstop⟩ := hlong
  have hs : I.Scales := Or.inr (hscale.imp (fun h => ⟨h,hd⟩) (fun h => ⟨h,hd⟩))
  obtain ⟨hh,_,hd₀,_,_⟩ := miss_step_scales I hN hs
  have hp' := (out_long_base hN I.h hscale).trans hp
  have hP := (zero_le_one.trans hp1).trans hp'
  have hL := mid_logScale_one_le N hN
  have hL0 := zero_le_one.trans hL
  have mono {X Y : ℝ} {s t : ℕ} (h : X ≤ Y) (he : s ≤ t) (hy : 0 ≤ Y) :
      X*logScale N^s ≤ Y*logScale N^t := mul_le_mul h (pow_le_pow_right₀ hL he) (by positivity) hy
  have hAW := mono (show A ≤ W by unfold W; linarith) (show l ≤ w by unfold w; omega) hW.le
  have hf : out_LongFast I Z (W*logScale N^w) := by
    intro u hu
    refine (hspeed u ⟨ht.start.trans hu.1,hu.2.trans hstop⟩).trans (mul_le_mul_of_nonneg_right
      ?_ (zero_le_one.trans hp1))
    exact (show F ≤ W by unfold W; linarith).trans (le_mul_of_one_le_right hW.le (one_le_pow₀ hL))
  obtain ⟨S₁,S₀,hcut⟩ := hsel E hE he N (by omega) hN I hs hd ht hp' hp Z hZ S
    (out_long_contact_mono I E Z S m₁ le_rfl hAW hP hh.le hd₀ hS) hf (hdata R jo J I hI ht)
  have hDV := mono ((show D ≤ W by unfold W; linarith).trans hV)
    ((show j ≤ w by unfold w; omega).trans hwv) (hW.le.trans hV)
  have hBC := mono ((show B ≤ W by unfold W; linarith).trans (hV.trans hC))
    ((show m ≤ w by unfold w; omega).trans (hwv.trans hvk)) (hW.le.trans (hV.trans hC))
  exact ⟨out_long_inherited_mono hN E Z I _ ((min_le_left _ _).trans (by linarith)) hBC hP hd₀.le hi,
    S₁,S₀,hfinish E hE he N (by omega) hN I hs hd ht hP
      (hup.trans (mul_le_mul_of_nonneg_right hDV (out_long_pp hh))) Z hZ S₁ S₀ hcut⟩

end ChaosF.Proofs
