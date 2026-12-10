import Collatz.ExtDefs

/-!
# Computational definitions for the verification up to `2^40` (no Mathlib)

`Collatz.Defs` and `Collatz.ExtDefs` are left unchanged (the existing chunks depend on them byte
for byte). This file adds

* `kstep8`: eight accelerated steps at once. For `x = 256 q + r`,
  `T^8 x = 3^(s_8 r) q + T^8 r` (`Collatz.iterate_affine`); the pairs `(3^(s_8 r), T^8 r)` are
  packed into the single numeral `tbl8` (32 bits per residue, 16 bits each), so one step costs a
  few GMP operations in the kernel.
* `kdesc8`, `cert8`, `sieve8`, `resExt8`: as `kdesc`, `cert`, `sieveExt`, `resExt`;
  `kdesc8` only compares at multiples of eight steps. Together about 15 times faster in the
  kernel than `resExt` (measured on chunks near `2^40`).
* `cycCheckC`: `cycCheck2` with the convergents of `log₂ 3` as parameters, and `cycCheck3`, its
  instance with the convergents `16785921 / 10590737 < log₂ 3 < 17087915 / 10781274`.

Soundness is in `Collatz.Big40Kernel`. The `kallFrom` combination lemmas are repeated here
(namespace `Collatz.Big40`, core Lean only), so that generated chunk and assembly modules can
combine their declarations without importing Mathlib.
-/

namespace Collatz

/-- Entry `r < 256` (bits `32 r` to `32 r + 31`) is `3^(s_8 r) * 2^16 + T^8 r`. -/
def tbl8 : Nat :=
  109199641413670968159643205420371393066791506190975850035699844251750301350078639423125010764898161336990076603213135305111173092930091942875481597272854194119383505928895532820702040033132491887734491942604884030116722167212764968095704071835200662829904976344634306887807969314704024039280293741073473669905821702521903257389711776193466060565072884767808648150180105888059349159464128344109888944689415567900596382703924555815382551097775771090143444759793393024498569360740898724492390960462454753181910338835713145916417680275169247829881892736423191757329899439845163324435294876059628794481082947363282566214916424689121746481856426120485145891603403181318842362600437051150144477177290302520148013890511551649746052870645523151026093548296796534720011178981585490604171946808149936761792684994434036086314267252071731314446690645392158659826653008750887237853425794463434026278686337631407168954964017586317065444665536928696440226644976285208796545425959109840210374206532968544610794523937615634104030741935072224777861179143432788739474201486873737160514484158888726090199609878123282930074531930340992572694040941117487063157236778924310230472427384174531575112395167589329415619400097002010124796508442690735091543051590619747756560195067957492892061244545301949360664190042265277464205994192542472422607351865175502538307915503388933279227454822004519852900188609912762183942904351265976539547878598706146545250948761816020439152150935484586855224920679984379027743265148496347231659001216743262665510838385860758724205638239697242476839330353559193479988282703339018744732493383739455506473292156954705615949598909656257498638006529984685782761127117369096757712795349600678000694113068477184786297520512099843959870630389577455844394136217559787375271480904217531481100126773173279292850139947924540367707508298109350835790540560179824952060276330516976242382266311775029547479488637289172961379149103741232225262592503783389682753987863742896646634937936429129220107277458067906357346400106483138879454753244770553437891557016589003329347745812612053676302866934033444892477475812178775755483509172240248480404751306756494316144415841948665464595851891870841226328051985700657282052986472481664881055213416731246610081539459365190034331448262389083076424687837180159806827294420606741302149048933930824936127547257015844917676148980612478784253193936787106520144138777552448283141892451613510035059603828131319745267301903477730562995201887852101632

/-- Eight accelerated steps: `kstep8 x = kstepT^[8] x` (`Collatz.kstep8_eq`). The `Nat`
functions are applied directly (not through `%`, `*`, ... notation) because the kernel then
skips the instance unfolding; this makes the check about three times faster. -/
def kstep8 (x : Nat) : Nat :=
  let e := Nat.mod (Nat.shiftRight tbl8 (Nat.mul 32 (Nat.mod x 256))) 4294967296
  Nat.add (Nat.mul (Nat.shiftRight e 16) (Nat.div x 256)) (Nat.mod e 65536)

/-- Does the orbit of `x` drop below `n0` at one of the times `8, 16, …, 8 fuel`? -/
def kdesc8 (n0 fuel x : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun _ rec x => Nat.blt (kstep8 x) n0 || rec (kstep8 x)) fuel x

/-- One step of `certAux8` after the symbolic step to `(a, b)`. -/
def certStep8 (K r : Nat) (rec : Nat → Nat → Bool) (a b : Nat) : Bool :=
  (Nat.blt a K && Nat.ble b r) || rec a b

/-- `certAux` written with `Nat.rec`, `Bool` and direct `Nat` functions (equal to `certAux`,
`Collatz.certAux8_eq`; about three times faster in the kernel). -/
def certAux8 (K r fuel a b : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ rec a b => Nat.beq (Nat.mod a 2) 0 &&
      cond (Nat.beq (Nat.mod b 2) 0) (certStep8 K r rec (Nat.div a 2) (Nat.div b 2))
        (certStep8 K r rec (Nat.mul 3 a) (Nat.add (Nat.mul 3 b) 1)))
    fuel a b

/-- `cert` via `certAux8` (`Collatz.cert8_eq`). -/
def cert8 (k r : Nat) : Bool := certAux8 (Nat.pow 2 k) r (2 * k + 1) (Nat.pow 2 k) r

/-- `sieveExt` with `cert8` at the nodes and `kdesc8` at the leaves. -/
def sieve8 (M0 M1 fuel : Nat) (d : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool)
    (fun j r => cert8 j r ||
      kallFrom (fun m => kdesc8 (2 ^ j * m + r) fuel (2 ^ j * m + r)) M0 (M1 - M0))
    (fun _ rec j r => cert8 j r || (rec (j + 1) r && rec (j + 1) (r + 2 ^ j))) d

/-- Check for the top-level class `r` mod `2^j0`, down to level `j0 + d`, for
`2^(j0+d) M0 ≤ n < 2^(j0+d) M1`. -/
def resExt8 (j0 d M0 M1 fuel r : Nat) : Bool := sieve8 M0 M1 fuel d j0 r

/-- `cycCheck2` with the bounds `lp / lq < log₂ 3 < up / uq` as parameters. -/
def cycCheckC (lp lq up uq N b : Nat) : Bool :=
  b == 0 || Nat.ble (b * (up * (3 * N) * KD + KN * uq)) ((uq * (3 * N) * KD) * (b * lp / lq + 1))

/-- `cycCheckC` with the convergents `16785921 / 10590737 < log₂ 3 < 17087915 / 10781274`. -/
def cycCheck3 (N b : Nat) : Bool := cycCheckC 16785921 10590737 17087915 10781274 N b

namespace Big40

theorem kall_spec {f : Nat → Bool} : ∀ {n : Nat}, kall f n = true → ∀ i, i < n → f i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    have e : kall f (n + 1) = (f n && kall f n) := rfl
    rw [e, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge i n with hi' | hi'
    · exact kall_spec h.2 i hi'
    · have : i = n := by omega
      subst this
      exact h.1

theorem kallFrom_spec {f : Nat → Bool} {lo len : Nat} (h : kallFrom f lo len = true) :
    ∀ i, lo ≤ i → i < lo + len → f i = true := by
  intro i h1 h2
  have := kall_spec h (i - lo) (by omega)
  have e : lo + (i - lo) = i := by omega
  rwa [e] at this

theorem kallFrom_append {f : Nat → Bool} {lo l1 l2 : Nat} (h1 : kallFrom f lo l1 = true)
    (h2 : kallFrom f (lo + l1) l2 = true) : kallFrom f lo (l1 + l2) = true := by
  have s1 := kallFrom_spec h1
  have s2 := kallFrom_spec h2
  unfold kallFrom
  suffices ∀ n, n ≤ l1 + l2 → kall (fun i => f (lo + i)) n = true from this _ (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro hn
    have e : kall (fun i => f (lo + i)) (n + 1) = (f (lo + n) && kall (fun i => f (lo + i)) n) :=
      rfl
    rw [e, Bool.and_eq_true]
    refine ⟨?_, ih (by omega)⟩
    rcases Nat.lt_or_ge n l1 with h | h
    · exact s1 _ (by omega) (by omega)
    · exact s2 _ (by omega) (by omega)

end Big40

end Collatz
