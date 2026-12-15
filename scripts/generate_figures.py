#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures for ARR-2026-3TG8KQ8WTF9M4SP7 v2."""

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def setup_style() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.2,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "figure.dpi": 300,
    })


def fig1_bernoulli_and_dyadic(out_dir: Path) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.6, 3.15), constrained_layout=True)

    # Panel A: Asymmetric Bernoulli(p) exact alpha_DSC(p) vs rational brackets vs Poincare gap 1
    p = np.linspace(1e-4, 0.4999, 600)
    alpha_dsc = 2.0 * (1.0 - 2.0 * p) / np.log((1.0 - p) / p)
    lower_rat = 4.0 * p * (1.0 - p)

    ax1.axhline(1.0, color="#1f4e79", linestyle="--", linewidth=1.4, label=r"Poincar\'e gap $\lambda_{\mathrm{gap}}(p) = 1$")
    ax1.plot(p, alpha_dsc, color="#b22222", linewidth=2.0, label=r"Exact $\alpha_{\mathrm{DSC}}(p) = \frac{2(1-2p)}{\ln((1-p)/p)}$")
    ax1.plot(p, lower_rat, color="#2e7d32", linestyle="-.", linewidth=1.5, label=r"Sharp rational floor $4p(1-p)$")
    ax1.fill_between(p, lower_rat, 1.0, color="#d9ead3", alpha=0.35)
    ax1.scatter([0.5], [1.0], color="#1f4e79", s=26, zorder=5)
    ax1.set_xlim(0.0, 0.52)
    ax1.set_ylim(0.0, 1.12)
    ax1.set_xlabel(r"Asymmetry parameter $p \in (0, 1/2]$")
    ax1.set_ylabel("Functional inequality constant")
    ax1.set_title("(a) Asymmetric 2-Point Bernoulli Brackets")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)
    ax1.grid(True, linestyle=":", alpha=0.45)

    # Panel B: Dyadic logarithmic collapse at p_m = 1/(2^m + 1)
    ms = np.arange(1, 13)
    pms = 1.0 / (2.0**ms + 1.0)
    facs = (2.0**ms - 1.0) / (2.0**ms + 1.0)
    exact_m = 2.0 * (1.0 - 2.0 * pms) / np.log((1.0 - pms) / pms)
    lo_m = (288.0 / (101.0 * ms)) * facs
    hi_m = (119.0 / (41.0 * ms)) * facs

    ax2.axhline(1.0, color="#1f4e79", linestyle="--", linewidth=1.3, label=r"$\lambda_{\mathrm{gap}}(p_m) = 1$")
    ax2.fill_between(ms, lo_m, hi_m, color="#fce5cd", alpha=0.8, label=r"Lean rational band $[\frac{288}{101m}, \frac{119}{41m}]\cdot\frac{2^m-1}{2^m+1}$")
    ax2.plot(ms, exact_m, "o-", color="#b22222", markersize=3.8, linewidth=1.6, label=r"Exact $\alpha_{\mathrm{DSC}}(p_m)$")
    ax2.set_xlim(0.8, 12.2)
    ax2.set_ylim(0.0, 1.15)
    ax2.set_xticks([1, 3, 5, 7, 9, 11])
    ax2.set_xlabel(r"Dyadic rarity index $m$ ($p_m = (2^m+1)^{-1}$)")
    ax2.set_ylabel("Constant value")
    ax2.set_title(r"(b) $\Theta(1/m)$ Collapse vs. Constant Gap")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)
    ax2.grid(True, linestyle=":", alpha=0.45)

    fig.savefig(out_dir / "fig1_bernoulli_lsi_vs_poincare.pdf", bbox_inches="tight")
    plt.close(fig)


def fig2_herbst_vs_geometric_tail(out_dir: Path) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.6, 3.15), constrained_layout=True)

    # Panel A: Sub-Gaussian Herbst tail vs Geometric chain exponential tail (q=1/4, gap >= 1/5)
    r_vals = np.linspace(0.5, 9.0, 200)
    herbst_disc = np.exp(-0.2 * r_vals**2)        # alpha = 1/5, L = 1 -> exp(-alpha r^2)
    herbst_cont = np.exp(-0.1 * r_vals**2)        # alpha = 1/5, L = 1 -> exp(-alpha r^2 / 2)
    k_int = np.arange(1, 10)
    geom_tail = 0.75 * (0.25 ** k_int)            # Exact lower floor (3/4) * (1/4)^k

    ax1.semilogy(k_int, geom_tail, "s-", color="#b22222", linewidth=1.8, markersize=4.5,
                 label=r"Geom. chain tail $\geq \frac{3}{4}4^{-k}$ ($\lambda_{\mathrm{gap}}\geq \frac{1}{5}$)")
    ax1.semilogy(r_vals, herbst_cont, "--", color="#1f4e79", linewidth=1.6,
                 label=r"Continuum Herbst $e^{-\alpha r^2/2}$ ($\alpha=\frac{1}{5}$)")
    ax1.semilogy(r_vals, herbst_disc, "-.", color="#2e7d32", linewidth=1.6,
                 label=r"Discrete Herbst $e^{-\alpha r^2}$ ($\alpha=\frac{1}{5}$)")
    ax1.set_xlim(0.5, 9.3)
    ax1.set_ylim(1e-8, 2.0)
    ax1.set_xlabel(r"Deviation $r$ (1-Lipschitz coordinate $f(k)=k$)")
    ax1.set_ylabel("Upper tail probability (log scale)")
    ax1.set_title("(a) Exponential vs. Sub-Gaussian Tail Separation")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)
    ax1.grid(True, which="both", linestyle=":", alpha=0.45)

    # Panel B: Geometric chain O(1/N) LSI collapse vs uniform Poincare gap >= 1/5
    ns = np.arange(2, 31)
    lsi_upper = 8.0 / (5.0 * ns * np.log(2.0))
    # Exact spike ratio at each N
    spike_ratios = []
    for n_val in ns:
        q = 0.25
        norm = (1.0 - q) / (1.0 - q ** (n_val + 1))
        p_n = norm * (q ** n_val)
        delta = q ** n_val
        z_val = p_n + (1.0 - p_n) * (delta ** 2)
        ent = (1.0 - p_n) * (delta ** 2) * np.log(delta ** 2) - z_val * np.log(z_val)
        dir_val = (4.0 / 5.0) * p_n * ((1.0 - delta) ** 2)
        spike_ratios.append(2.0 * dir_val / ent)

    ax2.axhline(0.2, color="#1f4e79", linestyle="--", linewidth=1.5, label=r"Uniform Poincar\'e floor $\lambda_{\mathrm{gap}} \geq 1/5$")
    ax2.plot(ns, lsi_upper, "--", color="#e67e22", linewidth=1.6, label=r"Lean upper bound $\frac{8}{5 N \ln 2}$")
    ax2.plot(ns, spike_ratios, "o-", color="#b22222", markersize=3.0, linewidth=1.5, label=r"Spike witness $2\mathcal{E}_N(h)/\mathrm{Ent}(h^2)$")
    ax2.set_xlim(1.5, 30.5)
    ax2.set_ylim(0.0, 1.25)
    ax2.set_xlabel(r"Chain length $N$ (state space $\{0,\dots,N\}$)")
    ax2.set_ylabel("Constant value")
    ax2.set_title(r"(b) $O(1/N)$ LSI Collapse Despite Uniform Gap")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)
    ax2.grid(True, linestyle=":", alpha=0.45)

    fig.savefig(out_dir / "fig2_herbst_vs_geometric_tail.pdf", bbox_inches="tight")
    plt.close(fig)


def fig3_rotor_and_holley_stroock(out_dir: Path) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.6, 3.15), constrained_layout=True)

    # Panel A: Periodic Wilson potential V(theta) = -beta cos(theta) and Hessian V''(theta) = beta cos(theta)
    theta = np.linspace(-np.pi, np.pi, 500)
    beta_val = 1.0
    v_th = -beta_val * np.cos(theta)
    v_dd = beta_val * np.cos(theta)

    ax1.axvspan(-np.pi, -np.pi / 2.0, color="#f4cccc", alpha=0.45, label=r"Concave antipodal region ($V'' < 0$)")
    ax1.axvspan(np.pi / 2.0, np.pi, color="#f4cccc", alpha=0.45)
    ax1.axhline(0.0, color="#444444", linewidth=0.8)
    ax1.plot(theta, v_th, color="#1f4e79", linewidth=1.8, label=r"$V(\theta) = -\beta\cos\theta$ ($\beta=1$)")
    ax1.plot(theta, v_dd, "--", color="#b22222", linewidth=1.8, label=r"$V''(\theta) = \beta\cos\theta$")
    ax1.set_xticks([-np.pi, -np.pi / 2.0, 0.0, np.pi / 2.0, np.pi])
    ax1.set_xticklabels([r"$-\pi$", r"$-\pi/2$", r"$0$", r"$\pi/2$", r"$\pi$"])
    ax1.set_xlim(-np.pi, np.pi)
    ax1.set_ylim(-1.25, 1.35)
    ax1.set_xlabel(r"Link angle $\theta \in [-\pi, \pi]$")
    ax1.set_ylabel("Potential / curvature")
    ax1.set_title("(a) Periodic Wilson Rotor Curvature Failure")
    ax1.legend(loc="lower center", frameon=True, framealpha=0.92, fontsize=7.6)
    ax1.grid(True, linestyle=":", alpha=0.45)

    # Panel B: Holley-Stroock exponential collapse vs exact double-well & Z2 Ising upper bounds
    b_vals = np.linspace(0.0, 8.0, 300)
    hs_diff = np.exp(-b_vals)
    hs_cond = np.exp(-2.0 * b_vals)
    dw_upper = 0.5 * np.exp(-b_vals)
    ising_upper = np.exp(-2.0 * b_vals)  # with B = beta, osc H = 2*beta

    ax2.semilogy(b_vals, hs_diff, color="#1f4e79", linewidth=1.8, label=r"Holley--Stroock floor $e^{-\mathrm{osc}\,V}$")
    ax2.semilogy(b_vals, dw_upper, "--", color="#b22222", linewidth=1.8, label=r"Double-well ceiling $\alpha_{\mathrm{LSI}}\leq \frac{1}{2}e^{-B}$")
    ax2.semilogy(b_vals, ising_upper, "-.", color="#2e7d32", linewidth=1.8, label=r"$\mathbb{Z}_2$ 2-spin ceiling $\alpha_{\mathrm{LSI}}\leq e^{-2\beta}$")
    ax2.set_xlim(0.0, 8.0)
    ax2.set_ylim(1e-7, 2.0)
    ax2.set_xlabel(r"Barrier / coupling parameter ($B$ or $\beta$)")
    ax2.set_ylabel("LSI constant bound (log scale)")
    ax2.set_title("(b) Exponential Sharpness of Holley--Stroock")
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.8)
    ax2.grid(True, which="both", linestyle=":", alpha=0.45)

    fig.savefig(out_dir / "fig3_rotor_curvature_and_double_well.pdf", bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    setup_style()
    repo_root = Path(__file__).resolve().parent.parent
    out_dir = repo_root / "figures"
    out_dir.mkdir(parents=True, exist_ok=True)
    fig1_bernoulli_and_dyadic(out_dir)
    fig2_herbst_vs_geometric_tail(out_dir)
    fig3_rotor_and_holley_stroock(out_dir)
    print("Generated 3 vector PDF figures in", out_dir)


if __name__ == "__main__":
    main()
