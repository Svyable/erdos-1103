import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Erdos1103.PrimeRescaling

/-- The actual original legal-prefix predicate, including self-sums. -/
def SquarefreeSums (F : Finset ℕ) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, Squarefree (a+b)

/-- The exact legal extension rule from the original scaffold. -/
def LegalExtension (F : Finset ℕ) (t : ℕ) : Prop :=
  t ∉ F ∧ SquarefreeSums (insert t F)

/-- If a positive squarefree sum lies below a prime p, its product
    with p remains squarefree. This is the arithmetic scaling adapter. -/
theorem prime_scale_squarefree {s p : ℕ}
    (hs : Squarefree s) (hpos : 0<s) (hp : p.Prime)
    (hsmall : s<p) : Squarefree (p*s) := by
  have hnot : ¬ p ∣ s := by
    intro hd
    have hl := Nat.le_of_dvd hpos hd
    omega
  have hc : p.Coprime s := (hp.coprime_iff_not_dvd).mpr hnot
  exact (Nat.squarefree_mul hc).mpr ⟨hp.squarefree,hs⟩

/-- Every positive finite legal configuration can be inflated by a
    prime larger than all its pair sums. All collisions with p are absent. -/
theorem prime_scale_legal (F : Finset ℕ)
    (hF : SquarefreeSums F)
    (hpos : ∀ a ∈ F, 0<a)
    {p : ℕ} (hp : p.Prime)
    (hlarge : ∀ a ∈ F, ∀ b ∈ F, a+b<p) :
    SquarefreeSums (F.image (fun a => p*a)) := by
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  have hs : Squarefree (x+y) := hF x hx y hy
  have hxy : 0 < x+y := by
    have hxp := hpos x hx
    omega
  have hbound := hlarge x hx y hy
  have hsq := prime_scale_squarefree hs hxy hp hbound
  have heq : p*x+p*y = p*(x+y) := (Nat.mul_add p x y).symm
  rw [heq]
  exact hsq

/-- Exact criterion for scaling a legal finite prefix by a fresh
    prime. Unlike a coarse p>max-sum bound, this is an if-and-only-if.
    The left side uses all self-sums and mixed sums. -/
theorem prime_scale_iff (F : Finset ℕ) (hF : SquarefreeSums F)
    {p : ℕ} (hp : p.Prime) :
    SquarefreeSums (F.image (fun a => p*a)) ↔
      (∀ a ∈ F, ∀ b ∈ F, ¬p ∣ a+b) := by
  constructor
  · intro hscaled a ha b hb
    have hma : p*a ∈ F.image (fun z => p*z) :=
      Finset.mem_image.mpr ⟨a,ha,rfl⟩
    have hmb : p*b ∈ F.image (fun z => p*z) :=
      Finset.mem_image.mpr ⟨b,hb,rfl⟩
    have hs : Squarefree (p*(a+b)) := by
      simpa only [Nat.mul_add] using hscaled (p*a) hma (p*b) hmb
    have hc : p.Coprime (a+b) := Nat.coprime_of_squarefree_mul hs
    exact (hp.coprime_iff_not_dvd).mp hc
  · intro hnot a ha b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    have hco : p.Coprime (x+y) :=
      (hp.coprime_iff_not_dvd).mpr (hnot x hx y hy)
    have hsq : Squarefree (p*(x+y)) :=
      (Nat.squarefree_mul hco).mpr ⟨hp.squarefree,hF x hx y hy⟩
    simpa only [Nat.mul_add] using hsq

/-- Every already legal finite prefix of positive integers yields
    arbitrarily high *new legal finite prefixes of the same size* by
    multiplying every element by a sufficiently large prime.
    This DOES NOT construct an infinite compatible nested chain. -/
theorem cofinally_large_legal_prime_scalings (F : Finset ℕ)
    (hF : SquarefreeSums F) (hpos : ∀ a ∈ F, 0<a)
    (hne : F.Nonempty) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧
      SquarefreeSums (F.image (fun a => p*a)) := by
  let M : ℕ := F.max' hne
  obtain ⟨p,hpbound,hprime⟩ :=
    Nat.exists_infinite_primes (max B (2*M)+1)
  have hpB : B<p := by omega
  have hpM : 2*M<p := by omega
  refine ⟨p,hpB,hprime,?_⟩
  apply prime_scale_legal F hF hpos hprime
  intro a ha b hb
  have haM : a ≤ M := Finset.le_max' F a ha
  have hbM : b ≤ M := Finset.le_max' F b hb
  omega

/-- The exact finite local sieve: every prime-square modulus dividing
    Q must reject both the new self-sum and all mixed sums with F. The
    definition does NOT assert anything about primes not dividing Q. -/
def LocallySquarefreeAt (F : Finset ℕ) (Q t : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p*p ∣ Q →
    (¬p*p ∣ t+t) ∧ (∀ a ∈ F, ¬p*p ∣ t+a)

/-- A single existing legal seed a0 supplies a universally compatible
    residue class for EVERY finite wheel Q, no matter how many old
    terms are in F. The original self-sums are essential. -/
theorem safe_residue_of_legal_prefix (F : Finset ℕ)
    (hF : SquarefreeSums F) {a0 t Q : ℕ}
    (ha0 : a0 ∈ F) (hmod : t ≡ a0 [MOD Q]) :
    LocallySquarefreeAt F Q t := by
  intro p hp hdivQ
  have hmodP : t ≡ a0 [MOD p*p] := hmod.of_dvd hdivQ
  have hsq0 : Squarefree (a0+a0) := hF a0 ha0 a0 ha0
  have hn0 : ¬p*p ∣ a0+a0 :=
    (Nat.squarefree_iff_prime_squarefree.mp hsq0) p hp
  constructor
  · intro hbad
    have hz : t+t ≡ 0 [MOD p*p] :=
      Nat.modEq_zero_iff_dvd.mpr hbad
    have hold : a0+a0 ≡ 0 [MOD p*p] :=
      (hmodP.add hmodP).symm.trans hz
    exact hn0 (Nat.modEq_zero_iff_dvd.mp hold)
  · intro a ha hbad
    have hsq : Squarefree (a0+a) := hF a0 ha0 a ha
    have hn : ¬p*p ∣ a0+a :=
      (Nat.squarefree_iff_prime_squarefree.mp hsq) p hp
    have hz : t+a ≡ 0 [MOD p*p] :=
      Nat.modEq_zero_iff_dvd.mpr hbad
    have hold : a0+a ≡ 0 [MOD p*p] :=
      (hmodP.add_right a).symm.trans hz
    exact hn (Nat.modEq_zero_iff_dvd.mp hold)

/-- An explicit finite-wheel candidate exists ABOVE the full prefix,
    with a height bound retaining the entire actual wheel modulus.
    The unresolved global step is clearing prime squares NOT in Q. -/
theorem local_wheel_candidate (F : Finset ℕ)
    (hF : SquarefreeSums F) (hne : F.Nonempty)
    {a0 Q : ℕ} (ha0 : a0 ∈ F) (hQ : 0<Q) :
    ∃ t : ℕ, F.max' hne < t ∧
      t ≤ F.max' hne + Q*(F.max' hne+1) ∧
      LocallySquarefreeAt F Q t := by
  let M : ℕ := F.max' hne
  let t : ℕ := a0+Q*(M+1)
  have haM : a0 ≤ M := Finset.le_max' F a0 ha0
  have hQ1 : 1 ≤ Q := by omega
  have hmul : M+1 ≤ Q*(M+1) := by
    calc
      M+1 = 1*(M+1) := by simp
      _ ≤ Q*(M+1) := Nat.mul_le_mul_right _ hQ1
  have htM : M<t := by
    dsimp [t]
    omega
  have htupper : t ≤ M+Q*(M+1) := by
    dsimp [t]
    omega
  have hmod : t ≡ a0 [MOD Q] := by
    dsimp [t]
    have hh : Q*(M+1)+a0 ≡ a0 [MOD Q] := Nat.ModEq.modulus_mul_add
    simpa only [Nat.add_comm] using hh
  exact ⟨t,htM,htupper,safe_residue_of_legal_prefix F hF ha0 hmod⟩

/-- The exact unproved arithmetic tail: square obstructions from
    prime squares not already included in the finite wheel Q. -/
def TailSquarefreeAt (F : Finset ℕ) (Q t : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬p*p ∣ Q →
    (¬p*p ∣ t+t) ∧ (∀ a ∈ F, ¬p*p ∣ t+a)

/-- A genuine legal extension is EQUIVALENT to finite-wheel clearance
    PLUS the large-prime-square tail, at the same t and the same F.
    The source's old pair sums are discharged by hF, not assumed anew. -/
theorem extension_iff_local_and_tail (F : Finset ℕ)
    (hF : SquarefreeSums F) (hne : F.Nonempty)
    (Q t : ℕ) (ht : F.max' hne < t) :
    LegalExtension F t ↔
      LocallySquarefreeAt F Q t ∧ TailSquarefreeAt F Q t := by
  constructor
  · intro hext
    have hs : Squarefree (t+t) :=
      hext.2 t (by simp) t (by simp)
    have hm : ∀ a ∈ F, Squarefree (t+a) := by
      intro a ha
      exact hext.2 t (by simp) a (by simp [ha])
    constructor
    · intro p hp _
      exact ⟨(Nat.squarefree_iff_prime_squarefree.mp hs p hp),
        fun a ha => (Nat.squarefree_iff_prime_squarefree.mp (hm a ha) p hp)⟩
    · intro p hp _
      exact ⟨(Nat.squarefree_iff_prime_squarefree.mp hs p hp),
        fun a ha => (Nat.squarefree_iff_prime_squarefree.mp (hm a ha) p hp)⟩
  · intro ⟨hloc,htail⟩
    have hnot : t ∉ F := by
      intro htF
      have hle := Finset.le_max' F t htF
      omega
    have hself : Squarefree (t+t) := by
      apply Nat.squarefree_iff_prime_squarefree.mpr
      intro p hp
      by_cases hQ : p*p ∣ Q
      · exact (hloc p hp hQ).1
      · exact (htail p hp hQ).1
    have hmix : ∀ a ∈ F, Squarefree (t+a) := by
      intro a ha
      apply Nat.squarefree_iff_prime_squarefree.mpr
      intro p hp
      by_cases hQ : p*p ∣ Q
      · exact (hloc p hp hQ).2 a ha
      · exact (htail p hp hQ).2 a ha
    refine ⟨hnot,?_⟩
    intro a ha b hb
    simp only [Finset.mem_insert] at ha hb
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · rw [ha,hb]
        exact hself
      · rw [ha]
        exact hmix b hb
    · rcases hb with hb | hb
      · rw [hb]
        simpa only [Nat.add_comm] using hmix a ha
      · exact hF a ha b hb

/-- The finite CRT wheel is NOT a complete extension theorem:
    F={1}, Q=4, t=9 is locally safe (t≡1 mod4), but 3² divides
    the repeated sum 2t=18. This is a genuine source-level falsifier. -/
theorem local_without_tail_falsifier :
    LocallySquarefreeAt ({1} : Finset ℕ) 4 9 ∧
      ¬ LegalExtension ({1} : Finset ℕ) 9 := by
  have hF : SquarefreeSums ({1} : Finset ℕ) := by
    intro a ha b hb
    have ha1 : a=1 := by simpa only [Finset.mem_singleton] using ha
    have hb1 : b=1 := by simpa only [Finset.mem_singleton] using hb
    rw [ha1,hb1]
    exact Nat.prime_two.squarefree
  have hmod : 9 ≡ 1 [MOD 4] := by decide
  have hloc := safe_residue_of_legal_prefix ({1} : Finset ℕ) hF
    (by simp : 1 ∈ ({1} : Finset ℕ)) hmod
  refine ⟨hloc,?_⟩
  intro hext
  have hself : Squarefree (9+9) := hext.2 9 (by simp) 9 (by simp)
  have hd : (3:ℕ)*3 ∣ 9+9 := by decide
  have hu := hself 3 hd
  have he : (3:ℕ)=1 := Nat.isUnit_iff.mp hu
  omega

/-- Every legal nonempty prefix has arbitrarily high locally safe
    candidates in ANY fixed nonzero wheel. This is unconditional, but
    says nothing about the prime squares outside that wheel. -/
theorem unbounded_local_wheel_candidates (F : Finset ℕ)
    (hF : SquarefreeSums F)
    {a0 Q : ℕ} (ha0 : a0 ∈ F) (hQ : 0<Q)
    (B : ℕ) :
    ∃ t : ℕ, B<t ∧ LocallySquarefreeAt F Q t := by
  let t : ℕ := a0+Q*(B+1)
  have hQ1 : 1≤Q := by omega
  have hh : B+1 ≤ Q*(B+1) := by
    calc
      B+1 = 1*(B+1) := by simp
      _ ≤ Q*(B+1) := Nat.mul_le_mul_right _ hQ1
  have ht : B<t := by dsimp [t]; omega
  have hmod : t ≡ a0 [MOD Q] := by
    dsimp [t]
    have h : Q*(B+1)+a0 ≡ a0 [MOD Q] := Nat.ModEq.modulus_mul_add
    simpa only [Nat.add_comm] using h
  exact ⟨t,ht,safe_residue_of_legal_prefix F hF ha0 hmod⟩

/-- Exactly the asymptotic sieve requirement on the SAME finite prefix:
    arbitrarily large real legal extensions are EQUIVALENT to finding
    arbitrarily large candidates clearing both the finite wheel and
    all remaining prime squares. Neither direction adds a conjectural
    squarefree-tuple supply assumption. -/
theorem unbounded_extensions_iff_tail_supply
    (F : Finset ℕ) (hF : SquarefreeSums F) (hne : F.Nonempty)
    (Q : ℕ) :
    (∀ B : ℕ, ∃ t : ℕ,
      max B (F.max' hne)<t ∧ LegalExtension F t) ↔
    (∀ B : ℕ, ∃ t : ℕ,
      max B (F.max' hne)<t ∧
        LocallySquarefreeAt F Q t ∧ TailSquarefreeAt F Q t) := by
  constructor
  · intro h B
    obtain ⟨t,ht,hlegal⟩ := h B
    exact ⟨t,ht,(extension_iff_local_and_tail F hF hne Q t
      (by omega)).mp hlegal⟩
  · intro h B
    obtain ⟨t,ht,hsafe⟩ := h B
    exact ⟨t,ht,(extension_iff_local_and_tail F hF hne Q t
      (by omega)).mpr hsafe⟩

/-- A fixed legal three-term pattern {1,5,21} can be prime-scaled
    cofinally. This certifies a nontrivial pattern, not an infinite chain. -/
theorem squarefree_two_times_prime {p : ℕ} (hp : p.Prime)
    (hneq : p≠2) : Squarefree (2*p) := by
  have hc : (2:ℕ).Coprime p :=
    (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hneq)
  exact (Nat.squarefree_mul hc).mpr
    ⟨Nat.prime_two.squarefree,hp.squarefree⟩

theorem legal_triple_base : SquarefreeSums ({1,5,21} : Finset ℕ) := by
  have h2 : Squarefree (2:ℕ) := Nat.prime_two.squarefree
  have h6 : Squarefree (6:ℕ) := by
    simpa using (squarefree_two_times_prime Nat.prime_three (by decide : 3≠2))
  have h10 : Squarefree (10:ℕ) := by
    simpa using (squarefree_two_times_prime Nat.prime_five (by decide : 5≠2))
  have h22 : Squarefree (22:ℕ) := by
    simpa using (squarefree_two_times_prime Nat.prime_eleven (by decide : 11≠2))
  have h26 : Squarefree (26:ℕ) := by
    have hp13 : (13:ℕ).Prime := by norm_num
    simpa using (squarefree_two_times_prime hp13 (by decide : 13≠2))
  have h42 : Squarefree (42:ℕ) := by
    have h37 : Squarefree (3*7:ℕ) := by
      have hc : (3:ℕ).Coprime 7 :=
        (Nat.coprime_primes Nat.prime_three Nat.prime_seven).mpr (by decide)
      exact (Nat.squarefree_mul hc).mpr
        ⟨Nat.prime_three.squarefree,Nat.prime_seven.squarefree⟩
    have h2c : (2:ℕ).Coprime (3*7) :=
      ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide)).mul_right
        ((Nat.coprime_primes Nat.prime_two Nat.prime_seven).mpr (by decide))
    have hsc : Squarefree (2*(3*7):ℕ) :=
      (Nat.squarefree_mul h2c).mpr ⟨Nat.prime_two.squarefree,h37⟩
    simpa using hsc
  intro a ha b hb
  have hx : a=1 ∨ a=5 ∨ a=21 := by simpa using ha
  have hy : b=1 ∨ b=5 ∨ b=21 := by simpa using hb
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first | exact h2 | exact h6 | exact h10 | exact h22 | exact h26 | exact h42

/-- Certified arbitrarily large legal 3-term prime-scaled patterns;
    they are NOT assumed to be nested across different primes. -/
theorem cofinally_large_legal_triples (B : ℕ) :
    ∃ p : ℕ, B<p ∧ p.Prime ∧
      SquarefreeSums (({1,5,21} : Finset ℕ).image (fun a => p*a)) := by
  apply cofinally_large_legal_prime_scalings
    ({1,5,21} : Finset ℕ) legal_triple_base
  · intro a ha
    have hcases : a=1 ∨ a=5 ∨ a=21 := by simpa using ha
    rcases hcases with rfl | rfl | rfl <;> decide
  · simp

/-- Every prime larger than ten produces an explicitly legal pair
    {m,5m}. The three self-and-mixed sums are 2m,6m,10m. -/
theorem prime_fivefold_extension {m : ℕ}
    (hp : m.Prime) (hlarge : 10<m) :
    LegalExtension ({m} : Finset ℕ) (5*m) := by
  have h2 : Squarefree (2:ℕ) := Nat.prime_two.squarefree
  have h6 : Squarefree (6:ℕ) := by
    have hc : (2:ℕ).Coprime 3 :=
      (Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide)
    have hs : Squarefree (2*3) :=
      (Nat.squarefree_mul hc).mpr
        ⟨Nat.prime_two.squarefree,Nat.prime_three.squarefree⟩
    simpa using hs
  have h10 : Squarefree (10:ℕ) := by
    have hc : (2:ℕ).Coprime 5 :=
      (Nat.coprime_primes Nat.prime_two Nat.prime_five).mpr (by decide)
    have hs : Squarefree (2*5) :=
      (Nat.squarefree_mul hc).mpr
        ⟨Nat.prime_two.squarefree,Nat.prime_five.squarefree⟩
    simpa using hs
  have hs2 : Squarefree (2*m) := by
    have hx := prime_scale_squarefree h2 (by decide : 0<2) hp (by omega : 2<m)
    simpa only [Nat.mul_comm] using hx
  have hs6 : Squarefree (6*m) := by
    have hx := prime_scale_squarefree h6 (by decide : 0<6) hp (by omega : 6<m)
    simpa only [Nat.mul_comm] using hx
  have hs10 : Squarefree (10*m) := by
    have hx := prime_scale_squarefree h10 (by decide : 0<10) hp hlarge
    simpa only [Nat.mul_comm] using hx
  constructor
  · simp only [Finset.mem_singleton]
    omega
  · intro a ha b hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · rw [ha,hb]
        have he : 5*m+5*m = 10*m := by omega
        rw [he]
        exact hs10
      · rw [ha,hb]
        have he : 5*m+m = 6*m := by omega
        rw [he]
        exact hs6
    · rcases hb with hb | hb
      · rw [ha,hb]
        have he : m+5*m = 6*m := by omega
        rw [he]
        exact hs6
      · rw [ha,hb]
        have he : m+m = 2*m := by omega
        rw [he]
        exact hs2

/-- A genuine square factor disproves squarefreeness, using the
    defining theorem, not a Boolean numeric oracle. -/
theorem square_obstruction {x d : ℕ}
    (hd : 1<d) (hdiv : d*d ∣ x) : ¬ Squarefree x := by
  intro hs
  have hu := hs d hdiv
  have he : d=1 := Nat.isUnit_iff.mp hu
  omega

/-- The candidate c*m with c=1,2,3,4 is NEVER a legal next term for
    a positive singleton m: either repeated terms or a square factor 4.
    This is a universal arithmetic obstruction independent of primality. -/
theorem low_scalar_impossible {m : ℕ} (_hm : 0<m) :
    ∀ c : ℕ, 1≤c → c<5 → ¬LegalExtension ({m} : Finset ℕ) (c*m) := by
  intro c hc hc5
  have hcases : c=1 ∨ c=2 ∨ c=3 ∨ c=4 := by omega
  rcases hcases with hc1 | hc2 | hc3 | hc4
  · subst c
    intro hh
    exact hh.1 (by simp)
  · subst c
    intro hh
    have hs : Squarefree (2*m+2*m) :=
      hh.2 (2*m) (by simp) (2*m) (by simp)
    have hdiv : (2:ℕ)*2 ∣ 2*m+2*m := by
      refine ⟨m,?_⟩
      omega
    exact square_obstruction (by decide) hdiv hs
  · subst c
    intro hh
    have hs : Squarefree (m+3*m) :=
      hh.2 m (by simp) (3*m) (by simp)
    have hdiv : (2:ℕ)*2 ∣ m+3*m := by
      refine ⟨m,?_⟩
      omega
    exact square_obstruction (by decide) hdiv hs
  · subst c
    intro hh
    have hs : Squarefree (4*m+4*m) :=
      hh.2 (4*m) (by simp) (4*m) (by simp)
    have hdiv : (2:ℕ)*2 ∣ 4*m+4*m := by
      refine ⟨2*m,?_⟩
      omega
    exact square_obstruction (by decide) hdiv hs

/-- Exact minimal universal positive scalar factor on prime
    singletons m>10: factor 5 succeeds, factors 1..4 all fail.
    This does NOT claim the actual next legal term equals 5m. -/
theorem fivefold_first_valid_scalar {m : ℕ}
    (hp : m.Prime) (hm : 10<m) :
    LegalExtension ({m} : Finset ℕ) (5*m) ∧
      (∀ c : ℕ, 1≤c → c<5 → ¬LegalExtension {m} (c*m)) := by
  exact ⟨prime_fivefold_extension hp hm,
    low_scalar_impossible (by omega : 0<m)⟩

/-- Every member of a legal prefix is odd. Even members make their
    own doubled sum divisible by 4. -/
theorem legal_member_odd {F : Finset ℕ} (hF : SquarefreeSums F)
    {a : ℕ} (ha : a ∈ F) : a%2=1 := by
  have hs : Squarefree (a+a) := hF a ha a ha
  by_cases he : a%2=0
  · have h4 : (2:ℕ)*2 ∣ a+a := by omega
    exact False.elim (square_obstruction (by decide) h4 hs)
  · have hm := Nat.mod_lt a (by decide : 0<2)
    omega

/-- A legal configuration occupies a SINGLE odd residue modulo 4.
    A pair mixing residues 1 and 3 would have a squareful sum. -/
theorem legal_one_mod_four_class {F : Finset ℕ}
    (hF : SquarefreeSums F)
    {a b : ℕ} (ha : a ∈ F) (hb : b ∈ F) :
    a%4=b%4 := by
  have haodd := legal_member_odd hF ha
  have hbodd := legal_member_odd hF hb
  have hs : Squarefree (a+b) := hF a ha b hb
  by_contra hneq
  have ha4 := Nat.mod_lt a (by decide : 0<4)
  have hb4 := Nat.mod_lt b (by decide : 0<4)
  have hdiv : (2:ℕ)*2 ∣ a+b := by omega
  exact (square_obstruction (by decide) hdiv) hs

/-- Every genuine next term inherits the old prefix's exact mod-4
    residue, a necessary wheel constraint absent from generic CRT
    coordinate assignments. -/
theorem extension_mod_four_locked {F : Finset ℕ} {t a : ℕ}
    (h : LegalExtension F t) (ha : a ∈ F) : t%4=a%4 := by
  apply legal_one_mod_four_class h.2
  · simp
  · simp [ha]

/-- An unconditional endpoint-sensitive extension bound for the large
    prime-singleton subfamily: the gap is at most 4m. -/
theorem prime_singleton_linear_extension {m : ℕ}
    (hp : m.Prime) (hm : 10<m) :
    ∃ t : ℕ, m<t ∧ t≤m+4*m ∧ LegalExtension ({m} : Finset ℕ) t := by
  refine ⟨5*m,?_,?_,prime_fivefold_extension hp hm⟩ <;> omega

#print axioms prime_scale_squarefree
#print axioms prime_scale_legal
#print axioms prime_scale_iff
#print axioms cofinally_large_legal_prime_scalings
#print axioms safe_residue_of_legal_prefix
#print axioms local_wheel_candidate
#print axioms extension_iff_local_and_tail
#print axioms local_without_tail_falsifier
#print axioms unbounded_local_wheel_candidates
#print axioms unbounded_extensions_iff_tail_supply
#print axioms squarefree_two_times_prime
#print axioms legal_triple_base
#print axioms cofinally_large_legal_triples
#print axioms prime_fivefold_extension
#print axioms square_obstruction
#print axioms low_scalar_impossible
#print axioms fivefold_first_valid_scalar
#print axioms legal_member_odd
#print axioms legal_one_mod_four_class
#print axioms extension_mod_four_locked
#print axioms prime_singleton_linear_extension
end Erdos1103.PrimeRescaling
