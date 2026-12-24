module
public import ChaosF.Section4.FrameDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace ChaosF.Proofs
open Filter Set
open scoped Topology

theorem ceil_partition (a b : ℝ) (hb : 0<b) (hab : b≤a) :
    1≤⌈a/b⌉₊ ∧ a/(⌈a/b⌉₊ : ℝ)∈Icc (b/2) b ∧
      a=(⌈a/b⌉₊ : ℝ)*(a/(⌈a/b⌉₊ : ℝ)) := by
  have ha : 0<a := hb.trans_le hab
  let n := ⌈a/b⌉₊
  have hn : 1≤n := Nat.one_le_ceil_iff.mpr (div_pos ha hb)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have h1 : a/b≤(n:ℝ) := Nat.le_ceil _
  have h2 : (n:ℝ)<a/b+1 := Nat.ceil_lt_add_one (div_nonneg ha.le hb.le)
  have h3 : 1≤a/b := (le_div_iff₀ hb).2 (by simpa using hab)
  refine ⟨hn,⟨?_,?_⟩,?_⟩
  · apply (le_div_iff₀ hn0).2
    have hh : (n:ℝ)≤2*(a/b) := by linarith
    have hh' := mul_le_mul_of_nonneg_right hh hb.le
    rw [mul_assoc,div_mul_cancel₀ _ hb.ne'] at hh'
    nlinarith
  · apply (div_le_iff₀ hn0).2
    exact (div_le_iff₀ hb).mp h1 |> fun h => by simpa [mul_comm] using h
  · field_simp

theorem floor_partition (a b : ℝ) (hb : 0<b) (hab : b≤a) :
    1≤⌊a/b⌋₊ ∧ (⌊a/b⌋₊ : ℝ)*b∈Icc (a/2) a := by
  have ha : 0<a := hb.trans_le hab
  let n := ⌊a/b⌋₊
  have h3 : 1≤a/b := (le_div_iff₀ hb).2 (by simpa using hab)
  have hn : 1≤n := (Nat.one_le_floor_iff _).mpr h3
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have h1 : (n:ℝ)≤a/b := Nat.floor_le (div_nonneg ha.le hb.le)
  have h2 : a/b<(n:ℝ)+1 := Nat.lt_floor_add_one _
  have hh : (a/b)/2≤n := by linarith
  refine ⟨hn,⟨?_,?_⟩⟩
  · have h := mul_le_mul_of_nonneg_right hh hb.le
    have he : (a/b)/2*b=a/2 := by field_simp
    rwa [he] at h
  · exact (le_div_iff₀ hb).mp h1

theorem powScale_pos (j : ℤ) {N : ℕ} (hN : 0<N) : 0<powScale j N := by
  unfold powScale
  exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _

theorem scale_eventually_half (j k : ℤ) (hjk : k<j) :
    ∃ N₀ : ℕ, ∀ N≥N₀, powScale k N≤powScale j N/2 := by
  have hη : 0<eta := by unfold eta; norm_num
  have hpos : 0<(j:ℝ)*eta-(k:ℝ)*eta := by
    have hh : (k:ℝ)<j := by exact_mod_cast hjk
    nlinarith [mul_pos (sub_pos.mpr hh) hη]
  have hh := (tendsto_rpow_atTop hpos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hh.eventually_ge_atTop 2 |>.and (eventually_ge_atTop 1))
  refine ⟨N₀,fun N hN => ?_⟩
  obtain ⟨hpow,hn⟩ := hN₀ N hN
  have hn0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  change 2≤(N:ℝ)^((j:ℝ)*eta-(k:ℝ)*eta) at hpow
  rw [Real.rpow_sub hn0] at hpow
  have hh := (le_div_iff₀ (Real.rpow_pos_of_pos hn0 _)).mp hpow
  unfold powScale
  linarith

theorem partition_lengths_proof (T : ℝ) (hT : 0 < T) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ nOuter T N ∧ 1 ≤ nInner T N ∧ 1 ≤ nAvg T N ∧
      blockLen T N ∈ Icc (scBigH N / 2) (scBigH N) ∧ outerLen T N ∈ Icc (sch1 N / 2) (sch1 N) ∧ innerLen T N ∈ Icc (scH N / 2) (scH N) ∧ avgLen T N ∈ Icc (scTau N / 2) (scTau N) ∧
      blockLen T N = nOuter T N * outerLen T N ∧ outerLen T N = nInner T N * innerLen T N := by
  have hpos : 0<(173979:ℝ)*eta := by unfold eta; norm_num
  have hbig := (tendsto_rpow_neg_atTop hpos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hb : ∀ᶠ N : ℕ in atTop, scBigH N≤T := by
    have hh := hbig.eventually (eventually_le_nhds hT)
    simpa [powScale,scBigH,Function.comp_def,neg_mul] using hh
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp hb
  obtain ⟨N₂,hN₂⟩ := scale_eventually_half (-173979) (-219583) (by norm_num)
  obtain ⟨N₃,hN₃⟩ := scale_eventually_half (-219583) (-260880) (by norm_num)
  obtain ⟨N₄,hN₄⟩ := scale_eventually_half (-100194) (-219583) (by norm_num)
  refine ⟨max 1 (max N₁ (max N₂ (max N₃ N₄))),?_⟩
  intro N hN
  have hN0 : 0<N := by omega
  have hB : 0<scBigH N := powScale_pos _ hN0
  have hh1 : 0<sch1 N := powScale_pos _ hN0
  have hh : 0<scH N := powScale_pos _ hN0
  have htau : 0<scTau N := powScale_pos _ hN0
  have hBout := hN₁ N (by omega)
  obtain ⟨_,hblock,_⟩ := ceil_partition T (scBigH N) hB hBout
  have hblock' : blockLen T N ∈ Icc (scBigH N/2) (scBigH N) := hblock
  have houter : sch1 N≤blockLen T N := (hN₂ N (by omega)).trans hblock'.1
  obtain ⟨hnO,hO,hOeq⟩ := ceil_partition (blockLen T N) (sch1 N) hh1 houter
  have hO' : outerLen T N ∈ Icc (sch1 N/2) (sch1 N) := hO
  have hinner : scH N≤outerLen T N := (hN₃ N (by omega)).trans hO'.1
  obtain ⟨hnI,hI,hIeq⟩ := ceil_partition (outerLen T N) (scH N) hh hinner
  have hcomp : sch1 N≤scTau N/2 := hN₄ N (by omega)
  have havg : outerLen T N≤scTau N := hO'.2.trans (hcomp.trans (by linarith))
  obtain ⟨hnA,hA⟩ := floor_partition (scTau N) (outerLen T N) (by linarith [hO'.1]) havg
  exact ⟨hnO,hnI,hnA,hblock',hO',hI,hA,hOeq,hIeq⟩

end ChaosF.Proofs
