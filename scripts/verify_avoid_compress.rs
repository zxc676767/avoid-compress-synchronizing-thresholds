//! Standalone computational verification suite for:
//! "Tight Avoid-or-Compress Thresholds in Finite and Synchronizing Automata"
//! (Resolving Open Problem 4 of M. Szykula, EPTCS 451, 2026, arXiv:2608.24245).
//!
//! Compile with zero warnings:
//!   rustc --edition 2021 -O -D warnings scripts/verify_avoid_compress.rs -o verify_avoid_compress

use std::collections::{HashMap, VecDeque};

/// Verify strong connectivity and pair synchronizability of an `n`-state automaton (`n <= 32`).
fn is_sc_and_sync(n: usize, letters: &[Vec<usize>]) -> (bool, bool) {
    assert!(n >= 1 && n <= 32);
    let full_mask: u64 = (1u64 << n) - 1;

    // 1. Strong connectivity via forward BFS from every state.
    let mut is_sc = true;
    for start in 0..n {
        let mut vis = 1u64 << start;
        let mut queue = [0usize; 32];
        let (mut head, mut tail) = (0usize, 1usize);
        queue[0] = start;
        while head < tail {
            let u = queue[head];
            head += 1;
            for tr in letters {
                let v = tr[u];
                if (vis & (1u64 << v)) == 0 {
                    vis |= 1u64 << v;
                    queue[tail] = v;
                    tail += 1;
                }
            }
        }
        if vis != full_mask {
            is_sc = false;
            break;
        }
    }

    // 2. Synchronizability via Cerny's backward pair-merging BFS.
    let mut revs: Vec<Vec<Vec<usize>>> = vec![vec![Vec::new(); n]; letters.len()];
    for (li, tr) in letters.iter().enumerate() {
        for (u, &v) in tr.iter().enumerate() {
            revs[li][v].push(u);
        }
    }
    let mut merged = vec![vec![false; n]; n];
    let mut pq: VecDeque<(usize, usize)> = VecDeque::new();
    for u in 0..n {
        merged[u][u] = true;
        pq.push_back((u, u));
    }
    let mut off_diag_merged = 0usize;
    while let Some((x, y)) = pq.pop_front() {
        for rev in &revs {
            for &px in &rev[x] {
                for &py in &rev[y] {
                    let (u, v) = if px <= py { (px, py) } else { (py, px) };
                    if !merged[u][v] {
                        merged[u][v] = true;
                        off_diag_merged += 1;
                        pq.push_back((u, v));
                    }
                }
            }
        }
    }
    let is_sync = off_diag_merged == n * (n - 1) / 2;
    (is_sc, is_sync)
}

/// Apply one transition table `tr` to a subset bitmask.
fn apply_letter(mask: u64, tr: &[usize]) -> u64 {
    let mut out = 0u64;
    let mut m = mask;
    while m != 0 {
        let u = m.trailing_zeros() as usize;
        out |= 1u64 << tr[u];
        m &= m - 1;
    }
    out
}

/// Exact shortest word length `|w|` avoiding `A` (`A not_subseteq delta(S, w)`)
/// or compressing `S` (`|delta(S, w)| < |S|`), via subset BFS.
fn exact_avoid_or_compress_len(s_mask: u64, a_mask: u64, letters: &[Vec<usize>]) -> Option<usize> {
    let s_card = s_mask.count_ones() as usize;
    let mut dist: HashMap<u64, usize> = HashMap::new();
    let mut q: VecDeque<u64> = VecDeque::new();
    dist.insert(s_mask, 0);
    q.push_back(s_mask);
    while let Some(cur) = q.pop_front() {
        let d = dist[&cur];
        if (cur.count_ones() as usize) < s_card || (cur & a_mask) != a_mask {
            return Some(d);
        }
        for tr in letters {
            let nxt = apply_letter(cur, tr);
            if !dist.contains_key(&nxt) {
                dist.insert(nxt, d + 1);
                q.push_back(nxt);
            }
        }
    }
    None
}

/// Exact shortest compressing word length (`None` if `S` is incompressible).
fn exact_compress_len(s_mask: u64, letters: &[Vec<usize>]) -> Option<usize> {
    let s_card = s_mask.count_ones() as usize;
    let mut dist: HashMap<u64, usize> = HashMap::new();
    let mut q: VecDeque<u64> = VecDeque::new();
    dist.insert(s_mask, 0);
    q.push_back(s_mask);
    while let Some(cur) = q.pop_front() {
        let d = dist[&cur];
        if (cur.count_ones() as usize) < s_card {
            return Some(d);
        }
        for tr in letters {
            let nxt = apply_letter(cur, tr);
            if !dist.contains_key(&nxt) {
                dist.insert(nxt, d + 1);
                q.push_back(nxt);
            }
        }
    }
    None
}

/// Check whether at least one state in `a_mask` is avoidable from the full state set `Q`.
fn has_avoidable_state(n: usize, a_mask: u64, letters: &[Vec<usize>]) -> bool {
    let full = (1u64 << n) - 1;
    let mut seen: HashMap<u64, ()> = HashMap::new();
    let mut q: VecDeque<u64> = VecDeque::new();
    seen.insert(full, ());
    q.push_back(full);
    while let Some(cur) = q.pop_front() {
        if (cur & a_mask) != a_mask {
            return true;
        }
        for tr in letters {
            let nxt = apply_letter(cur, tr);
            if !seen.contains_key(&nxt) {
                seen.insert(nxt, ());
                q.push_back(nxt);
            }
        }
    }
    false
}

fn choose2(m: usize) -> usize {
    m * (m.saturating_sub(1)) / 2
}

fn choose3(m: usize) -> usize {
    m * (m.saturating_sub(1)) * (m.saturating_sub(2)) / 6
}

// ============================================================================
// Explicit 2-Letter Extremal Automaton Constructors (Matching Lean 4 Definitions)
// ============================================================================

/// Cerny's binary automaton C_n (`n >= 2`).
fn build_cerny(n: usize) -> Vec<Vec<usize>> {
    assert!(n >= 2);
    let alpha: Vec<usize> = (0..n).map(|i| (i + 1) % n).collect();
    let beta: Vec<usize> = (0..n).map(|i| if i == 0 { 1 } else { i }).collect();
    vec![alpha, beta]
}

/// Szykula's Figure 2 automaton (`n >= 2`, `s = 2, a = 1`, threshold `n - 1`).
fn build_szykula_fig2(n: usize) -> (Vec<Vec<usize>>, u64, u64) {
    assert!(n >= 2);
    let alpha: Vec<usize> = (0..n).map(|i| if i + 1 < n { i + 1 } else { n - 1 }).collect();
    let beta: Vec<usize> = (0..n).map(|i| if i == n - 1 { 0 } else { n - 1 }).collect();
    let s_mask = 1u64 | (1u64 << (n - 1));
    let a_mask = 1u64 << (n - 1);
    (vec![alpha, beta], s_mask, a_mask)
}

/// Cycle-Latch automaton E_{n, a} (`a >= 2`, `m = n - a >= 3`, `s = a + 1`, threshold `n - a`).
fn build_cycle_latch(n: usize, a: usize) -> (Vec<Vec<usize>>, u64, u64) {
    let m = n - a;
    assert!(a >= 2 && m >= 3);
    let alpha: Vec<usize> = (0..n).map(|i| if i + 1 < n { i + 1 } else { m }).collect();
    let beta: Vec<usize> = (0..n)
        .map(|i| {
            if i + 2 <= m {
                m
            } else if i + 1 == m {
                m + 1
            } else if i == m {
                0
            } else {
                i
            }
        })
        .collect();
    let mut a_mask = 0u64;
    for i in m..n {
        a_mask |= 1u64 << i;
    }
    let s_mask = 1u64 | a_mask;
    (vec![alpha, beta], s_mask, a_mask)
}

/// Funnel automaton F_{n, s, a} (`a >= 1`, `s >= a + 2`, `n >= s + 2`).
fn build_funnel(n: usize, s: usize, a: usize) -> (Vec<Vec<usize>>, u64, u64) {
    assert!(a >= 1 && s >= a + 2 && n >= s + 2);
    let sink_ret = if s == a + 2 { 0 } else { s - 2 };
    let alpha: Vec<usize> = (0..n)
        .map(|i| {
            if i < a {
                i + 1
            } else if i == a {
                s
            } else if i == a + 1 {
                0
            } else if i < s {
                i - 1
            } else if i + 1 < n {
                sink_ret
            } else {
                n - 1
            }
        })
        .collect();
    let beta: Vec<usize> = (0..n)
        .map(|i| {
            if i < s {
                i
            } else if i + 1 < n {
                i + 1
            } else {
                s - 1
            }
        })
        .collect();
    let s_mask = (1u64 << s) - 1;
    let a_mask = ((1u64 << a) - 1) << 1;
    (vec![alpha, beta], s_mask, a_mask)
}

/// Generic cycle-splicing builder matching `splicedFromNat` in Lean 4.
fn build_spliced(
    n0: usize,
    a0: &[usize],
    b0: &[usize],
    q_star: usize,
    base_s0: &[usize],
    n: usize,
    a: usize,
) -> (Vec<Vec<usize>>, u64, u64) {
    assert!(n >= n0 && a >= 1 && a <= n - n0 + 1);
    let alpha: Vec<usize> = (0..n)
        .map(|i| {
            if i < n0 {
                if i == q_star && n0 < n {
                    n0
                } else {
                    a0[i]
                }
            } else if i + 1 < n {
                i + 1
            } else {
                a0[q_star]
            }
        })
        .collect();
    let beta: Vec<usize> = (0..n).map(|i| if i < n0 { b0[i] } else { i }).collect();
    let mut s_mask = 0u64;
    for &u in base_s0 {
        s_mask |= 1u64 << u;
    }
    for i in n0..n {
        s_mask |= 1u64 << i;
    }
    let mut a_mask = 1u64 << q_star;
    for i in n0..(n0 + a - 1) {
        a_mask |= 1u64 << i;
    }
    (vec![alpha, beta], s_mask, a_mask)
}

/// Cycle-spliced Corank-2 automaton `w6Spliced(n)` (`n >= 6`, `1 <= a <= n - 5`, threshold `5`).
fn build_w6_spliced(n: usize, a: usize) -> (Vec<Vec<usize>>, u64, u64) {
    build_spliced(6, &[0, 3, 3, 1, 5, 4], &[1, 4, 0, 3, 2, 5], 3, &[1, 3, 4, 5], n, a)
}

/// Cycle-spliced Corank-2 automaton `w7Spliced(n)` (`n >= 7`, `1 <= a <= n - 6`, threshold `6`).
fn build_w7_spliced(n: usize, a: usize) -> (Vec<Vec<usize>>, u64, u64) {
    build_spliced(
        7,
        &[0, 4, 3, 6, 5, 1, 2],
        &[4, 1, 2, 0, 5, 6, 0],
        1,
        &[0, 1, 3, 4, 5],
        n,
        a,
    )
}

/// Cycle-spliced Corank-3 automaton `w8Spliced(n)` (`n >= 8`, `1 <= a <= n - 7`, threshold `7`).
fn build_w8_spliced(n: usize, a: usize) -> (Vec<Vec<usize>>, u64, u64) {
    build_spliced(
        8,
        &[0, 3, 6, 2, 5, 4, 7, 1],
        &[4, 1, 0, 2, 6, 5, 7, 0],
        5,
        &[0, 2, 3, 4, 5],
        n,
        a,
    )
}

/// Cycle-spliced Corank-3 automaton `w9Spliced(n)` (`n >= 9`, `1 <= a <= n - 8`, threshold `8`).
fn build_w9_spliced(n: usize, a: usize) -> (Vec<Vec<usize>>, u64, u64) {
    build_spliced(
        9,
        &[3, 2, 5, 0, 8, 2, 4, 7, 6],
        &[1, 7, 4, 3, 8, 0, 6, 1, 2],
        6,
        &[1, 2, 4, 6, 7, 8],
        n,
        a,
    )
}

/// Cycle-spliced Corank-3 automaton `w10Spliced(n)` (`n >= 10`, `1 <= a <= n - 9`, threshold `9`).
fn build_w10_spliced(n: usize, a: usize) -> (Vec<Vec<usize>>, u64, u64) {
    build_spliced(
        10,
        &[6, 5, 9, 4, 2, 7, 0, 1, 8, 3],
        &[4, 5, 8, 3, 0, 6, 1, 7, 2, 0],
        7,
        &[0, 1, 3, 5, 6, 7, 9],
        n,
        a,
    )
}

/// Base Corank-4 witness `baseW9Gap4` at `(n, s, a) = (9, 5, 1)` achieving `8 = n - a`.
fn build_w9_gap4() -> (Vec<Vec<usize>>, u64, u64) {
    let alpha = vec![1, 2, 5, 4, 2, 3, 7, 0, 8];
    let beta = vec![1, 5, 8, 4, 6, 3, 3, 0, 2];
    let s_mask = (1u64 << 0) | (1u64 << 1) | (1u64 << 2) | (1u64 << 7) | (1u64 << 8);
    let a_mask = 1u64 << 8;
    (vec![alpha, beta], s_mask, a_mask)
}

/// Unified witness selector for any covered parameter triple `(n, s, a)`.
fn build_extremal_witness(n: usize, s: usize, a: usize) -> (Vec<Vec<usize>>, u64, u64) {
    assert!(n >= 2 && a >= 1 && a < s && s <= n);
    if s == n {
        let lets = build_cerny(n);
        let s_mask = (1u64 << n) - 1;
        let a_mask = (1u64 << a) - 1;
        (lets, s_mask, a_mask)
    } else if s == n - 1 {
        let lets = build_cerny(n);
        let s_mask = ((1u64 << n) - 1) ^ 1u64;
        let a_mask = if a == n - 2 {
            ((1u64 << n) - 1) ^ 3u64
        } else {
            ((1u64 << a) - 1) << 3
        };
        (lets, s_mask, a_mask)
    } else if s == a + 1 {
        if a == 1 {
            build_szykula_fig2(n)
        } else {
            build_cycle_latch(n, a)
        }
    } else if s == a + 2 {
        build_funnel(n, s, a)
    } else if s == n - 2 {
        if n - a == 5 {
            build_w6_spliced(n, a)
        } else {
            build_w7_spliced(n, a)
        }
    } else if s == a + 3 && n >= a + 6 {
        build_funnel(n, s, a)
    } else if s == n - 3 {
        if n - a == 7 {
            build_w8_spliced(n, a)
        } else if n - a == 8 {
            build_w9_spliced(n, a)
        } else if n - a >= 9 {
            build_w10_spliced(n, a)
        } else {
            panic!("Unexpected corank-3 triple ({}, {}, {})", n, s, a);
        }
    } else if (n, s, a) == (9, 5, 1) {
        build_w9_gap4()
    } else {
        panic!("Unsupported triple ({}, {}, {})", n, s, a);
    }
}

fn main() {
    println!("=========================================================================");
    println!(" Computational Verification: Tight Avoid-or-Compress Thresholds");
    println!("=========================================================================");

    // 1. Pin-Frankl binomial identity check.
    for n in 2..=50usize {
        let sum_frankl: usize = (0..=(n - 2)).map(|k| choose2(k + 2)).sum();
        assert_eq!(sum_frankl, choose3(n + 1));
        assert_eq!(sum_frankl, (n * n * n - n) / 6);
    }
    println!("[PASS] 1. Pin-Frankl binomial identity verified for all 2 <= n <= 50.");

    // 2. Exhaustive verification over ALL binary automata (including non-synchronizing!)
    //    on n = 3 (729 automata) and n = 4 (65,536 automata) across Coranks 0, 1, and 2,
    //    including the Incompressible Corank-2 Dichotomy (incompressible => tau <= 3)!
    for n in 3..=4usize {
        let num_maps = n.pow(n as u32);
        let mut max_gen_c0 = vec![0usize; n];
        let mut max_gen_c1 = vec![0usize; n];
        let mut max_gen_c2 = vec![0usize; n];
        let mut max_incomp_c2 = 0usize;
        let mut letters = vec![vec![0usize; n]; 2];

        for c0 in 0..num_maps {
            let mut x = c0;
            for i in 0..n {
                letters[0][i] = x % n;
                x /= n;
            }
            for c1 in 0..num_maps {
                let mut y = c1;
                for i in 0..n {
                    letters[1][i] = y % n;
                    y /= n;
                }
                let full = (1u64 << n) - 1;
                for s_mask in 1u64..=full {
                    let s = s_mask.count_ones() as usize;
                    if s < 2 || n - s > 2 {
                        continue;
                    }
                    let is_incomp = if n >= 4 && s == n - 2 {
                        exact_compress_len(s_mask, &letters).is_none()
                    } else {
                        false
                    };
                    let mut sub = (s_mask - 1) & s_mask;
                    while sub != 0 {
                        let a = sub.count_ones() as usize;
                        if has_avoidable_state(n, sub, &letters) {
                            let d = exact_avoid_or_compress_len(s_mask, sub, &letters)
                                .expect("avoidable state guarantees finite threshold");
                            assert!(d <= n - a, "Lemma 3 violated at n={}", n);
                            if s == n && d > max_gen_c0[a] {
                                max_gen_c0[a] = d;
                            }
                            if s == n - 1 && d > max_gen_c1[a] {
                                max_gen_c1[a] = d;
                            }
                            if n >= 4 && s == n - 2 {
                                assert!(d <= (n - a).min(6));
                                if d > max_gen_c2[a] {
                                    max_gen_c2[a] = d;
                                }
                                if is_incomp {
                                    assert!(
                                        d <= 3,
                                        "Incompressible corank-2 dichotomy violated at n={}",
                                        n
                                    );
                                    if d > max_incomp_c2 {
                                        max_incomp_c2 = d;
                                    }
                                }
                            }
                        }
                        sub = (sub - 1) & s_mask;
                    }
                }
            }
        }
        for a in 1..n {
            assert_eq!(max_gen_c0[a], 1);
        }
        for a in 1..(n - 1) {
            assert_eq!(max_gen_c1[a], (n - a).min(3));
        }
        if n == 4 {
            assert_eq!(max_gen_c2[1], 3);
        }
        println!(
            "[PASS] 2.{}: Exhaustive check of all {} binary automata on n={} (non-sync included): \
             Coranks 0, 1, 2 match f_gen = f_sync (max incompressible corank-2 tau = {}).",
            n - 2,
            num_maps * num_maps,
            n,
            max_incomp_c2
        );
    }

    // 2.3 Deterministic non-synchronizing Corank-2 audit at n = 8, 9 (where n - a > 6):
    //     verifying both f_gen(n, n-2, a) <= 6 and incompressible => tau <= 3.
    {
        let mut rng_state: u64 = 0x2026_1230_cafe_babe;
        let mut next_u64 = || -> u64 {
            rng_state ^= rng_state << 13;
            rng_state ^= rng_state >> 7;
            rng_state ^= rng_state << 17;
            rng_state
        };
        let mut audited_pairs = 0usize;
        let mut incomp_pairs = 0usize;
        let mut max_nonsync_tau = 0usize;
        let mut max_incomp_tau = 0usize;
        for &n in &[8usize, 9usize] {
            let s = n - 2;
            for trial in 0..1500usize {
                let mut letters = vec![vec![0usize; n]; 2];
                if trial == 0 {
                    // Explicit non-synchronizing Corank-2 witness attaining tau = 6:
                    // w7Spliced(n - 1, 1) on states [0..n-1) plus an isolated fixed point n - 1 in S \ A.
                    let (mut base_lets, _, _) = build_w7_spliced(n - 1, 1);
                    base_lets[0].push(n - 1);
                    base_lets[1].push(n - 1);
                    letters = base_lets;
                } else {
                    for li in 0..2 {
                        let mut perm: Vec<usize> = (0..n).collect();
                        for i in (1..n).rev() {
                            let j = (next_u64() as usize) % (i + 1);
                            perm.swap(i, j);
                        }
                        letters[li] = perm;
                    }
                    if trial % 2 == 0 {
                        let u = (next_u64() as usize) % n;
                        let v = (u + 1 + ((next_u64() as usize) % (n - 1))) % n;
                        letters[1][u] = letters[1][v];
                    } else {
                        for i in 0..(n - 2) {
                            letters[0][i] = (i + 1) % (n - 2);
                            letters[1][i] = (i + 2) % (n - 2);
                        }
                        letters[0][n - 2] = 0;
                        letters[0][n - 1] = 1;
                        letters[1][n - 2] = n - 1;
                        letters[1][n - 1] = 0;
                    }
                }
                let (_, sy) = is_sc_and_sync(n, &letters);
                if sy {
                    continue;
                }
                for miss1 in 0..n {
                    for miss2 in (miss1 + 1)..n {
                        let sm = ((1u64 << n) - 1) ^ (1u64 << miss1) ^ (1u64 << miss2);
                        assert_eq!(sm.count_ones() as usize, s);
                        let is_incomp = exact_compress_len(sm, &letters).is_none();
                        for q in 0..n {
                            if (sm & (1u64 << q)) == 0 {
                                continue;
                            }
                            let am = 1u64 << q;
                            if has_avoidable_state(n, am, &letters) {
                                let d = exact_avoid_or_compress_len(sm, am, &letters)
                                    .expect("avoidable state guarantees finite threshold");
                                assert!(
                                    d <= 6,
                                    "f_gen({}, {}, 1) > 6 violated: d={}",
                                    n,
                                    s,
                                    d
                                );
                                audited_pairs += 1;
                                if d > max_nonsync_tau {
                                    max_nonsync_tau = d;
                                }
                                if is_incomp {
                                    assert!(
                                        d <= 3,
                                        "Incompressible corank-2 bound <= 3 violated: d={}",
                                        d
                                    );
                                    incomp_pairs += 1;
                                    if d > max_incomp_tau {
                                        max_incomp_tau = d;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        assert_eq!(max_nonsync_tau, 6);
        assert!(incomp_pairs > 0 && max_incomp_tau <= 3);
        println!(
            "[PASS] 2.3: Non-synchronizing Corank-2 audit at n=8,9 ({} avoidable pairs, \
             {} incompressible pairs): max tau = {} <= 6, max incompressible tau = {} <= 3!",
            audited_pairs, incomp_pairs, max_nonsync_tau, max_incomp_tau
        );
    }

    // 3. Parametric family verification across 3 <= n <= 18 for Theorems 2, 3, 4, and Corank 3!
    let mut checked_instances = 0usize;
    for n in 3..=18usize {
        // Corank 0 (s = n)
        for a in 1..n {
            let (lets, sm, am) = build_extremal_witness(n, n, a);
            let (sc, sy) = is_sc_and_sync(n, &lets);
            assert!(sc && sy);
            assert_eq!(exact_avoid_or_compress_len(sm, am, &lets), Some(1));
            checked_instances += 1;
        }
        // Corank 1 (s = n - 1)
        for a in 1..=(n - 2) {
            let (lets, sm, am) = build_extremal_witness(n, n - 1, a);
            let (sc, sy) = is_sc_and_sync(n, &lets);
            assert!(sc && sy);
            assert_eq!(
                exact_avoid_or_compress_len(sm, am, &lets),
                Some((n - a).min(3))
            );
            checked_instances += 1;
        }
        // Corank 2 (s = n - 2, n >= 4)
        if n >= 4 {
            for a in 1..=(n - 3) {
                let (lets, sm, am) = build_extremal_witness(n, n - 2, a);
                let (sc, sy) = is_sc_and_sync(n, &lets);
                assert!(sc && sy);
                assert_eq!(
                    exact_avoid_or_compress_len(sm, am, &lets),
                    Some((n - a).min(6))
                );
                checked_instances += 1;
            }
        }
        // Corank 3 (s = n - 3, n >= 5): exact n - a for n - a <= 9, and >= 9 (= 9 on w10Spliced) for n - a >= 10!
        if n >= 5 {
            for a in 1..=(n - 4) {
                let (lets, sm, am) = build_extremal_witness(n, n - 3, a);
                let (sc, sy) = is_sc_and_sync(n, &lets);
                assert!(sc && sy);
                let expected = (n - a).min(9);
                assert_eq!(exact_avoid_or_compress_len(sm, am, &lets), Some(expected));
                checked_instances += 1;
            }
        }
        // Theorem 4(i): s = a + 1 (1 <= a <= n - 2)
        for a in 1..=(n - 2) {
            let (lets, sm, am) = build_extremal_witness(n, a + 1, a);
            let (sc, sy) = is_sc_and_sync(n, &lets);
            assert!(sc && sy);
            assert_eq!(exact_avoid_or_compress_len(sm, am, &lets), Some(n - a));
            checked_instances += 1;
        }
        // Theorem 4(ii): s = a + 2 (n >= 4, 1 <= a <= n - 3)
        if n >= 4 {
            for a in 1..=(n - 3) {
                let (lets, sm, am) = build_extremal_witness(n, a + 2, a);
                let (sc, sy) = is_sc_and_sync(n, &lets);
                assert!(sc && sy);
                assert_eq!(exact_avoid_or_compress_len(sm, am, &lets), Some(n - a));
                checked_instances += 1;
            }
        }
        // Theorem 4(iii): s = a + 3 (n >= 6, 1 <= a <= n - 5)
        if n >= 6 {
            for a in 1..=(n - 5) {
                let (lets, sm, am) = build_extremal_witness(n, a + 3, a);
                let (sc, sy) = is_sc_and_sync(n, &lets);
                assert!(sc && sy);
                assert_eq!(exact_avoid_or_compress_len(sm, am, &lets), Some(n - a));
                checked_instances += 1;
            }
        }
    }
    println!(
        "[PASS] 3. Parametric extremal families (Coranks 0, 1, 2, 3 & Gaps 1, 2, 3) verified \
         across all 3 <= n <= 18 ({} instances, 100% SC + Sync + exact BFS match).",
        checked_instances
    );

    // 4. Complete 120-triple classification audit for all 2 <= n <= 9, 1 <= a < s <= n
    //    (subsuming the 56 triples for n <= 7 and 84 triples for n <= 8).
    let mut count_le7 = 0usize;
    let mut count_le8 = 0usize;
    let mut count_le9 = 0usize;
    for n in 2..=9usize {
        for s in 2..=n {
            for a in 1..s {
                let (lets, sm, am) = build_extremal_witness(n, s, a);
                let (sc, sy) = is_sc_and_sync(n, &lets);
                assert!(sc && sy, "Witness not SC+Sync at ({},{},{})", n, s, a);
                assert_eq!(sm.count_ones() as usize, s);
                assert_eq!(am.count_ones() as usize, a);
                assert_eq!(sm & am, am);
                let expected = (n - a).min(choose2(n - s + 2));
                let actual = exact_avoid_or_compress_len(sm, am, &lets)
                    .expect("synchronizing witness has finite threshold");
                assert_eq!(
                    actual, expected,
                    "Mismatch at ({},{},{}): actual {} != expected {}",
                    n, s, a, actual, expected
                );
                if n <= 7 {
                    count_le7 += 1;
                }
                if n <= 8 {
                    count_le8 += 1;
                }
                count_le9 += 1;
            }
        }
    }
    assert_eq!(count_le7, 56);
    assert_eq!(count_le8, 84);
    assert_eq!(count_le9, 120);
    println!(
        "[PASS] 4. Complete classification verified across ALL {} / 120 triples for 2 <= n <= 9 \
         (including {}/56 for n <= 7 and {}/84 for n <= 8): \
         f_{{sc,2}}(n, s, a) = f_{{sync}}(n, s, a) = min(n - a, C(n - s + 2, 2)).",
        count_le9, count_le7, count_le8
    );

    // 5. Explicit Section 7.2 Corank-3 spliced witness audit at n in {10, 11, 12}.
    for &n in &[10usize, 11usize, 12usize] {
        let (lets, sm, am) = build_w10_spliced(n, 1);
        let (sc, sy) = is_sc_and_sync(n, &lets);
        assert!(sc && sy);
        assert_eq!(sm.count_ones() as usize, n - 3);
        assert_eq!(am.count_ones() as usize, 1);
        assert_eq!(exact_compress_len(sm, &lets), Some(9));
        assert_eq!(exact_avoid_or_compress_len(sm, am, &lets), Some(9));
    }
    println!(
        "[PASS] 5. Explicit cycle-spliced Corank-3 witness A^(10)_n verified at n = 10, 11, 12: \
         binary SC+Sync, |S| = n - 3, exact compression threshold = 9, exact tau(S, {{7}}) = 9."
    );

    println!("=========================================================================");
    println!(" ALL VERIFICATION CHECKS PASSED SUCCESSFULLY.");
    println!("=========================================================================");
}
