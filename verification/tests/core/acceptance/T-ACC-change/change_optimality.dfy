// change_optimality.dfy
//
// FORMAL PROOF that the dynamic program in change.brava (function `solve`)
// computes a MINIMUM-cardinality multiset of coins summing to the target,
// or the correct "cannot make" / "negative target" outcome.
//
// Audience: Brava reviewers. The method `Solve` below mirrors `solve`
// loop-for-loop and contract-for-contract, so the correspondence to the
// Brava source can be checked by eye:
//
//   Brava                                  Dafny
//   ----------------------------------     ------------------------------
//   coins: List(Amount)                    coins: seq<nat>
//   best_count: Map(Amount, Coin_count)    bc: map<nat,nat>
//   best_coin:  Map(Amount, Amount)        bk: map<nat,nat>
//   contains_key(best_count, x)            x in bc
//   best_count[x]                          bc[x]
//   for a in 1..big_target                 while a <= T (a := 1, step 1)
//   for c in coins                         while j < |coins|
//   best_c = 1_000_000  (sentinel)         bestC := T + 1   (see note)
//   if cand < best_c                       if cand < bestC
//
// The proof is over UNBOUNDED nat, so it is domain-independent: it holds
// for every target, not merely the canonical cases. The Brava range types
// (Amount, Coin_count = 0..1_000_000) are a refinement of this model.
//
// ---- The sentinel fix, made visible ----------------------------------
// change.brava initialises best_c to 1_000_000, the MAXIMUM representable
// Coin_count. That is a latent bug: for an amount whose true minimum count
// is exactly 1_000_000, `cand < best_c` is `1_000_000 < 1_000_000` = false,
// so the amount is wrongly reported unreachable. This proof initialises the
// sentinel to BIG = target + 1 and PROVES every achievable count is at most
// the amount it makes (<= target < BIG), so the sentinel strictly dominates
// every real candidate. The one-line Brava fix is therefore:
//     mutable best_c: Coin_count = big_target + 1    # was 1_000_000
// (or widen the sentinel's headroom otherwise).
//
// ---- Modelling assumptions, stated explicitly ------------------------
//  * 0 !in coins (every coin >= 1). The Brava Amount type permits a
//    0-value coin, but no MINIMAL solution ever uses one, and the Exercism
//    oracle assumes positive denominations. Flagged here, not proven; it is
//    the `coins[i] >= 1` precondition below.
//  * coins is treated BY VALUE (the set of denominations). Order and
//    duplicates affect only the reconstruction tie-break, which is an
//    oracle-EQUALITY question (does the reconstructed multiset equal the
//    canonical list), not an OPTIMALITY question. Oracle equality is a
//    finite per-input enumeration, out of scope for this proof. See the
//    change.brava header analysis.
//  * sort_ascending is a permutation; it preserves the multiset and the
//    length of the reconstructed solution, hence preserves both validity
//    and optimality. Modelled as out of scope (a separate, elementary
//    selection-sort permutation lemma); the proof establishes optimality
//    of the UNSORTED reconstruction `picked`, which sorting then reorders.

// ======================================================================
// Spec layer: what "a change" and "an optimal change" mean.
// ======================================================================

function Sum(s: seq<nat>): nat
{
  if |s| == 0 then 0 else s[0] + Sum(s[1..])
}

ghost function CoinSet(coins: seq<nat>): set<nat>
{
  set i | 0 <= i < |coins| :: coins[i]
}

// s is a change for amount a: every element is an available coin, and the
// elements sum to a. (A multiset, represented as a sequence.)
ghost predicate IsChange(s: seq<nat>, coins: set<nat>, a: nat)
{
  (forall i :: 0 <= i < |s| ==> s[i] in coins) && Sum(s) == a
}

ghost predicate Makeable(coins: set<nat>, a: nat)
{
  exists s :: IsChange(s, coins, a)
}

// n is OPTIMAL for a: achievable with exactly n coins, and no change of a
// uses fewer than n coins.
ghost predicate IsOpt(coins: set<nat>, a: nat, n: nat)
{
  (exists s :: IsChange(s, coins, a) && |s| == n) &&
  (forall s :: IsChange(s, coins, a) ==> n <= |s|)
}

// ======================================================================
// Arithmetic lemmas about Sum.
// ======================================================================

// Sum splits off the LAST element (Sum is defined head-recursively).
lemma SumLast(s: seq<nat>)
  requires |s| > 0
  ensures Sum(s) == Sum(s[..|s|-1]) + s[|s|-1]
{
  if |s| == 1 {
    assert s[..0] == [];
  } else {
    SumLast(s[1..]);
    assert s[1..][..|s[1..]|-1] == s[1..|s|-1];
    assert s[1..][|s[1..]|-1] == s[|s|-1];
    assert s[..|s|-1][1..] == s[1..|s|-1];
  }
}

// Sum of a concatenation with a singleton.
lemma SumConcatSingle(t: seq<nat>, c: nat)
  ensures Sum(t + [c]) == Sum(t) + c
{
  if |t| == 0 {
    assert t + [c] == [c];
  } else {
    SumConcatSingle(t[1..], c);
    assert (t + [c])[1..] == t[1..] + [c];
    assert (t + [c])[0] == t[0];
  }
}

// With all coins >= 1, a change of a uses at most a coins. This is what
// bounds every achievable count below the BIG sentinel.
lemma LenLeSum(s: seq<nat>)
  requires forall i :: 0 <= i < |s| ==> s[i] >= 1
  ensures |s| <= Sum(s)
{
  if |s| == 0 {
  } else {
    LenLeSum(s[1..]);
  }
}

// ======================================================================
// Decomposition / composition: the change recurrence.
// ======================================================================

// Any change for a positive amount ends in some coin c (<= a); dropping it
// yields a change for a - c.
lemma DecomposeChange(s: seq<nat>, coins: set<nat>, a: nat)
  requires IsChange(s, coins, a)
  requires a > 0
  ensures |s| > 0
  ensures var c := s[|s|-1];
          c in coins && c <= a && IsChange(s[..|s|-1], coins, a - c)
{
  if |s| == 0 {
    assert Sum(s) == 0;   // contradicts Sum(s) == a > 0
  }
  SumLast(s);
  var c := s[|s|-1];
  assert forall i :: 0 <= i < |s[..|s|-1]| ==> s[..|s|-1][i] == s[i];
}

// Appending a coin c (<= a) to a change for a - c yields a change for a.
lemma ComposeChange(t: seq<nat>, coins: set<nat>, c: nat, a: nat)
  requires c in coins && c <= a
  requires IsChange(t, coins, a - c)
  ensures IsChange(t + [c], coins, a) && |t + [c]| == |t| + 1
{
  SumConcatSingle(t, c);
  assert forall i :: 0 <= i < |t + [c]| ==>
      (t + [c])[i] == (if i < |t| then t[i] else c);
}

// ======================================================================
// The algorithm, mirroring solve(), with the optimality contract.
// ======================================================================

datatype Outcome = Coins(values: seq<nat>) | CannotMake | Negative

method Solve(coins: seq<nat>, target: int) returns (r: Outcome)
  requires forall i :: 0 <= i < |coins| ==> coins[i] >= 1   // 0 !in coins
  ensures r.Negative? ==> target < 0
  ensures r.CannotMake? ==> target >= 0 && !Makeable(CoinSet(coins), target)
  ensures r.Coins? ==>
      target >= 0 &&
      IsChange(r.values, CoinSet(coins), target) &&
      IsOpt(CoinSet(coins), target, |r.values|)
{
  if target < 0 {
    return Negative;                       // Brava: return Negative_target
  }
  var T: nat := target;
  ghost var C := CoinSet(coins);

  // best_count / best_coin. bc[x] = optimal coin count for makeable x.
  var bc: map<nat, nat> := map[0 := 0];    // Brava: put(best_count, 0, 0)
  var bk: map<nat, nat> := map[];

  assert IsChange([], C, 0);               // [] witnesses Makeable(C, 0)
  assert IsOpt(C, 0, 0);

  // ---- Outer DP loop: for a in 1..big_target ------------------------
  var a := 1;
  while a <= T
    invariant 1 <= a <= T + 1
    invariant 0 in bc && bc[0] == 0
    invariant forall x :: x in bc ==> 0 <= x < a
    invariant forall x :: 0 <= x < a ==> (x in bc <==> Makeable(C, x))
    invariant forall x :: x in bc ==> IsOpt(C, x, bc[x])
    invariant forall x :: x in bc ==> bc[x] <= x
    invariant forall x :: x in bk <==> (x in bc && x > 0)
    invariant forall x :: x in bk ==>
        bk[x] in C && 1 <= bk[x] <= x &&
        (x - bk[x]) in bc && bc[x] == bc[x - bk[x]] + 1
  {
    // ---- Inner loop: scan coins for the best predecessor ------------
    var bestC := T + 1;                    // sentinel BIG (see header note)
    var bestK := 0;
    var found := false;
    var j := 0;
    while j < |coins|
      invariant 0 <= j <= |coins|
      invariant found <==>
          (exists i :: 0 <= i < j && coins[i] <= a && (a - coins[i]) in bc)
      invariant found ==>
          bestK in C && 1 <= bestK <= a &&
          (a - bestK) in bc && bestC == bc[a - bestK] + 1 && bestC <= a
      invariant !found ==> bestC == T + 1
      invariant forall i :: (0 <= i < j && coins[i] <= a && (a - coins[i]) in bc
          ==> bestC <= bc[a - coins[i]] + 1)
    {
      var c := coins[j];
      if c <= a && (a - c) in bc {
        var cand := bc[a - c] + 1;         // bc[a-c] <= a-c, so cand <= a < BIG
        if cand < bestC {                  // Brava: if cand < best_c
          bestC := cand;
          bestK := c;
          found := true;
        }
      }
      j := j + 1;
    }

    if found {
      // -- Upper bound: a change of a with exactly bestC coins exists. --
      assert IsOpt(C, a - bestK, bc[a - bestK]);
      ghost var w: seq<nat> :| IsChange(w, C, a - bestK) && |w| == bc[a - bestK];
      ComposeChange(w, C, bestK, a);
      assert IsChange(w + [bestK], C, a) && |w + [bestK]| == bestC;

      // -- Lower bound: every change of a has at least bestC coins. -----
      forall s | IsChange(s, C, a)
        ensures bestC <= |s|
      {
        DecomposeChange(s, C, a);
        var c := s[|s|-1];
        var pref := s[..|s|-1];
        assert IsChange(pref, C, a - c);          // predecessor change
        assert Makeable(C, a - c);                // witnessed by pref
        assert (a - c) in bc;                     // a-c < a, invariant
        assert IsOpt(C, a - c, bc[a - c]);
        assert bc[a - c] <= |pref|;               // optimality lower bound
        // c in C ==> c == coins[i] for some i, so the inner-loop min applies
        assert exists i :: 0 <= i < |coins| && coins[i] == c;
        assert bestC <= bc[a - c] + 1;
      }
      assert IsOpt(C, a, bestC);

      bc := bc[a := bestC];                // put(best_count, a, best_c)
      bk := bk[a := bestK];                // put(best_coin,  a, best_k)
    } else {
      // -- a is unmakeable: no coin yields a makeable predecessor. ------
      if Makeable(C, a) {
        ghost var s :| IsChange(s, C, a);
        DecomposeChange(s, C, a);
        var c := s[|s|-1];
        assert IsChange(s[..|s|-1], C, a - c);
        assert Makeable(C, a - c);
        assert (a - c) in bc;
        assert exists i :: 0 <= i < |coins| && coins[i] == c;
        assert found;                      // contradicts the else branch
      }
      assert !Makeable(C, a);
    }
    a := a + 1;
  }

  // After the loop, bc holds exactly the makeable amounts in [0, T].
  if T !in bc {
    assert !Makeable(C, T);
    return CannotMake;                     // Brava: return Cannot_make
  }

  // ---- Reconstruction: walk best_coin back to 0 ---------------------
  var picked: seq<nat> := [];
  var cur := T;
  while cur > 0
    invariant 0 <= cur <= T
    invariant cur in bc
    invariant IsChange(picked, C, T - cur)
    invariant |picked| + bc[cur] == bc[T]
    decreases cur
  {
    assert cur in bk;                      // cur in bc && cur > 0
    var k := bk[cur];                      // Brava: k = best_coin[cur]
    assert (cur - k) in bc && bc[cur] == bc[cur - k] + 1;
    ComposeChange(picked, C, k, T - cur + k);
    picked := picked + [k];                // append(picked, k)
    cur := cur - k;                        // cur = cur - k
  }

  // cur == 0, bc[0] == 0  ==>  |picked| == bc[T] == IsOpt count for T.
  assert IsChange(picked, C, T);
  assert |picked| == bc[T];
  assert IsOpt(C, T, bc[T]);
  return Coins(picked);                    // Brava: Coins(sort_ascending(picked))
}
